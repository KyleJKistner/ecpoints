import MRChecks.Scale
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# A dual reduction and a nonzero test at one of two consecutive orders

The lattice Q need not coincide with the dual of P. Divide the pairing by
its common power, then reduce it against P/πP. This gives a map from Q
into the full dual of the first residual space. Its image need only be
nonzero.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.ReducedPair
open MRChecks.Generators MRChecks.Power Module

variable {R M N X : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    {p : ℕ} [Fact p.Prime] [AddCommGroup X] [Module (ZMod p) X]
    (π : R) (red : R →+* ZMod p) (d : M →+ X)

structure QuotientData : Prop where
  zero : red π = 0
  linear : ∀ c x, d (c • x) = red c • d x
  onto : Function.Surjective d
  ker : ∀ x, d x = 0 → ∃ z, x = π • z

def first (h : QuotientData π red d) : Reduction (p := p) π M X :=
  ⟨d,red,h.zero,h.linear⟩

theorem second (h : QuotientData π red d) (F : M →ₗ[R] N →ₗ[R] R) :
    ∃ y : Reduction (p := p) π N (Dual (ZMod p) X),
      ∀ a b, y.val b (d a) = red (F a b) := by
  choose u hu using h.onto
  let B (x : X) (b : N) := red (F (u x) b)
  have eq (a : M) (b : N) : B (d a) b = red (F a b) := by
    obtain ⟨z,hz⟩ := h.ker (u (d a) - a) (by rw [map_sub,hu,sub_self])
    apply sub_eq_zero.mp
    change red (F (u (d a)) b) - _ = 0
    rw [← map_sub, ← LinearMap.sub_apply, ← map_sub, hz]
    simp [h.zero]
  have plus (b : N) (x y : X) : B (x+y) b = B x b + B y b := by
    obtain ⟨a,rfl⟩ := h.onto x
    obtain ⟨z,rfl⟩ := h.onto y
    rw [← map_add,eq,eq,eq,map_add,LinearMap.add_apply,map_add]
  have scalar (b : N) (c : ZMod p) (x : X) : B (c • x) b = c • B x b := by
    obtain ⟨a,rfl⟩ := h.onto x
    have hc : red (c.val : R) = c := by simp
    rw [show c • d a = d ((c.val : R) • a) by rw [h.linear,hc],eq,eq,
      map_smul,LinearMap.smul_apply,smul_eq_mul,map_mul,hc,smul_eq_mul]
  let g (b : N) : Dual (ZMod p) X :=
    { toFun := fun x => B x b
      map_add' := plus b
      map_smul' := scalar b }
  let j : N →+ Dual (ZMod p) X :=
    { toFun := g
      map_zero' := by
        ext x
        change B x 0 = 0
        simp [B]
      map_add' := by
        intro b e
        ext x
        change B x (b+e) = B x b + B x e
        simp [B] }
  have hl (c : R) (b : N) : j (c • b) = red c • j b := by
    ext x
    change B x (c • b) = red c • B x b
    simp [B]
  exact ⟨⟨j,red,h.zero,hl⟩,eq⟩

variable {k : ℕ}

def system (U : Set (Fin k) → Submodule (ZMod p) (X × Dual (ZMod p) X))
    (remaining : Set (Fin k) → Set (Fin k) → ℕ) : Bipair.System p k where
  X := X
  Y := Dual (ZMod p) X
  pairing := Dual.eval _ _
  separates := by
    intro y hy
    by_contra! hn
    exact hy (LinearMap.ext hn)
  U := U
  remaining := remaining

/-- The scale is fixed before choosing either order. The slot predicates
below record only where the primal and dual generators occur. -/
theorem consecutive [IsDomain R] (odd : (2 : ZMod p) ≠ 0) (nz : π ≠ 0)
    (residue : ∀ u, red u = 0 → ∃ z, u = π * z)
    (B : M →ₗ[R] N →ₗ[R] R) (unit : ∃ x y, B x y = 1)
    (l : ℕ) (P : Submodule R M) (Q : Submodule R N)
    (hp : multiples π l M ≤ P) (hq : multiples π l N ≤ Q)
    (s : Set M) (t : Set N)
    (gp : P = Submodule.span R s ⊔ multiples π (l+1) M)
    (gq : Q = Submodule.span R t ⊔ multiples π (l+1) N)
    (r : P →+ X) (hr : QuotientData π red r)
    (L R' : Set (Fin k)) :
    ∃ (h : ℕ) (y : Reduction (p := p) π Q (Dual (ZMod p) X)),
      h ≤ 2*l ∧
      (∃ F : P →ₗ[R] Q →ₗ[R] R, ∀ a b, B a.val b.val = π^h * F a b ∧
        y.val b (r a) = red (F a b)) ∧
      ∀ (U : Set (Fin k) → Submodule (ZMod p) (X × Dual (ZMod p) X))
        (remaining : Set (Fin k) → Set (Fin k) → ℕ),
      (∀ a : P, a.val ∈ s → ∃ I ⊆ L, ∃ b, (r a,b) ∈ U I) →
      (∀ b : Q, b.val ∈ t → ∃ I ⊆ R', ∃ a, (a,y.val b) ∈ U I) →
      Bipair.generates (system U remaining) L R' ∧
      (Bipair.detected (system U remaining) L R' 0 ∨
       Bipair.detected (system U remaining) L R' 1) := by
  obtain ⟨h,F,bound,divided,a,b,nonzero⟩ := Scale.lattices π B red nz residue unit P Q l hp hq
  obtain ⟨y,eval⟩ := second π red r hr F
  have survives : y.val b ≠ 0 := by
    intro vanish
    apply nonzero
    rw [← eval,vanish]
    rfl
  refine ⟨h,y,bound,⟨F,fun x z => ⟨divided x z,eval x z⟩⟩,?_⟩
  intro U remaining left right
  have gen := Generators.both π (system U remaining) L R' (first π red r hr) y
    gp hp gq hq hr.onto ⟨b,survives⟩ left right
  exact ⟨gen,Bipair.consecutive _ _ _ odd gen⟩

end MRChecks.ReducedPair
#print axioms MRChecks.ReducedPair.consecutive
#print axioms MRChecks.ReducedPair.second
