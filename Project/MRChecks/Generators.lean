import MRChecks.Stable
import MRChecks.Bipair

/-!
# From recorded lattice generators to the two parity tests

All generators need only be recorded modulo π^(l+1). If P contains
π^l T, the ambiguity is killed on P/πP. The same argument applies
to a scaled reduction on a second lattice Q.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Generators
open Submodule MRChecks.Power

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (π : R) {l : ℕ} {s : Set M} {P : Submodule R M}

/-- Reduction modulo π inside the newly selected lattice, even though
the original records had been taken in the ambient one. -/
theorem recorded (full : P = span R s ⊔ multiples π (l+1) M)
    (depth : multiples π l M ≤ P) :
    span R {x : P | x.val ∈ s} ⊔ multiples π 1 P = ⊤ := by
  apply Submodule.map_injective_of_injective P.injective_subtype
  rw [map_subtype_top,Submodule.map_sup,map_span]
  have inc : span R s ≤ P := full.symm ▸ le_sup_left
  have eq : P.subtype '' {x : P | x.val ∈ s} = s := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · exact fun h => ⟨⟨y,inc (subset_span h)⟩,h,rfl⟩
  rw [eq]
  refine le_antisymm (sup_le inc ?_) ?_
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · apply le_trans full.le
    apply sup_le_sup le_rfl
    rintro x ⟨y,rfl⟩
    let z : P := ⟨π^l • y,depth ⟨y,rfl⟩⟩
    refine ⟨π ^ 1 • z,⟨z,rfl⟩,?_⟩
    change π ^ 1 • (π^l • y) = _
    rw [← mul_smul,← pow_add,add_comm 1]

variable {p k : ℕ} [Fact p.Prime]

structure Reduction (π : R) (M X : Type) [AddCommGroup M] [Module R M]
    [AddCommGroup X] [Module (ZMod p) X] where
  val : M →+ X
  scalar : R → ZMod p
  zero : scalar π = 0
  linear : ∀ a x, val (a • x) = scalar a • val x

theorem reaches {X : Type} [AddCommGroup X] [Module (ZMod p) X]
    (z : Reduction (p := p) π P X) (W : Submodule (ZMod p) X)
    (full : P = span R s ⊔ multiples π (l+1) M)
    (depth : multiples π l M ≤ P)
    (image : ∀ x : P, x.val ∈ s → z.val x ∈ W) :
    ∀ x : P, z.val x ∈ W := by
  intro x
  have mem : x ∈ span R {x : P | x.val ∈ s} ⊔ multiples π 1 P := by
    rw [recorded π full depth]
    exact mem_top
  obtain ⟨y,hy,u,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp mem
  rw [map_add,pow_one,z.linear,z.zero,zero_smul,add_zero]
  apply Submodule.span_induction (p := fun y _ => z.val y ∈ W) _ _ _ _ hy
  · exact image
  · rw [map_zero]
    exact W.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact W.add_mem hx hy
  · intro a x _ hx
    rw [z.linear]
    exact W.smul_mem _ hx

variable {Q : Submodule R N} {t : Set N} (S : Bipair.System p k)
    (L B : Set (Fin k))

theorem both (x : Reduction (p := p) π P S.X) (y : Reduction (p := p) π Q S.Y)
    (full : P = span R s ⊔ multiples π (l+1) M)
    (depth : multiples π l M ≤ P)
    (full' : Q = span R t ⊔ multiples π (l+1) N)
    (depth' : multiples π l N ≤ Q)
    (onto : Function.Surjective x.val) (survives : ∃ q, y.val q ≠ 0)
    (left : ∀ a : P, a.val ∈ s → ∃ I ⊆ L, ∃ b, (x.val a,b) ∈ S.U I)
    (right : ∀ b : Q, b.val ∈ t → ∃ I ⊆ B, ∃ a, (a,y.val b) ∈ S.U I) :
    Bipair.generates S L B := by
  constructor
  · apply top_unique
    intro c _
    obtain ⟨a,rfl⟩ := onto c
    exact reaches π x _ full depth (fun u hu => subset_span (left u hu)) a
  · obtain ⟨b,hb⟩ := survives
    by_contra gone
    apply hb
    apply (Submodule.mem_bot (R := ZMod p)).mp
    apply reaches π y _ full' depth' _ b
    intro v hv
    obtain ⟨I,hi,a,mem⟩ := right v hv
    rw [Submodule.mem_bot]
    exact by_contra fun h => gone ⟨I,hi,(a,y.val v),mem,h⟩

end MRChecks.Generators
#print axioms MRChecks.Generators.both
