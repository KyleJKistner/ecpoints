import MRField.Release.Selmer.ContinuousTailField
import MRField.Release.Selmer.RowsJet

/-!
# The upper end of Poitou–Tate and the silent marked place

The duality between compact H² and global H¹ does not address the next
degree. Here only injectivity of compact H³ into the dual of global H⁰
is needed, for self-dual coefficients. A single silent Frobenius in
the finite image kills the global fixed space after reduction.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousTail
open Boundary ContinuousFibre ResidualSplitting Extension

variable {k V Λ S : Type*} [Field k] [AddCommGroup V] [Module k V] [Group Λ]
    {A : Sites Λ S} {L : Λ →* Module.End k V}
    {N : Λ → Filter Λ} {O : ∀ v, A.D v → Filter (A.D v)}
    (G : Diagram A L N O)

/-- Degree n+1 of the ordinary compact-support complex. -/
abbrev CompactCo (_G : Diagram A L N O) (n : ℕ) :=
  Co k V N (n+1) × (∀ v, Co k V (O v) n)

/-- The cone of restriction, shifted down by one degree. -/
def compactD (n : ℕ) : CompactCo G n →ₗ[k] CompactCo G (n+1) where
  toFun x := (globalD G (n+1) x.1, fun v => res G v (n+1) x.1 - localD G v n (x.2 v))
  map_add' x y := by
    refine Prod.ext (map_add _ _ _) ?_
    funext v
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
    abel
  map_smul' r x := by
    refine Prod.ext (map_smul _ _ _) ?_
    funext v
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,smul_sub,RingHom.id_apply]

theorem compactD_comp (n : ℕ) : compactD G (n+1) ∘ₗ compactD G n = 0 := by
  apply LinearMap.ext
  intro x
  refine Prod.ext (d_d L G.mul G.act (n+1) x.1) ?_
  funext v
  change res G v (n+2) (globalD G (n+1) x.1) -
    localD G v (n+1) (res G v (n+1) x.1 - localD G v n (x.2 v)) = 0
  have hz : localD G v (n+1) (localD G v n (x.2 v)) = 0 := d_d _ _ _ _ _
  rw [res_comm,map_sub,hz,sub_zero,sub_self]

abbrev CompactH3 := ordinary (compactD G 1) (compactD G 2)

/-- Global invariants of the residual representation. -/
def globalH0 (L : Λ →* Module.End k V) : Submodule k V where
  carrier := {x | ∀ g, L g x = x}
  zero_mem' := fun g => map_zero _
  add_mem' := fun hx hy g => by rw [map_add,hx g,hy g]
  smul_mem' := fun r _ hx g => by rw [map_smul,hx g]

/-- The injective half of top-degree Poitou–Tate for self-dual
coefficients. Neither a positive local condition nor a Selmer group
occurs in the two spaces. -/
def TopDuality : Prop :=
  ∃ e : CompactH3 G →ₗ[k] (globalH0 L →ₗ[k] k), Function.Injective e

theorem compactH3_vanish (fixed : ∀ x, (∀ g, L g x = x) → x = 0)
    (pt : TopDuality G) : Subsingleton (CompactH3 G) := by
  obtain ⟨e,he⟩ := pt
  refine ⟨fun a b => he ?_⟩
  apply LinearMap.ext
  intro x
  have hx : x = 0 := Subtype.ext (fixed _ x.property)
  rw [hx,map_zero,map_zero]

namespace Cohomology

variable {J X Y Z : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    {P Q D : J → Type*} [∀ j, AddCommGroup (P j)] [∀ j, Module k (P j)]
    [∀ j, AddCommGroup (Q j)] [∀ j, Module k (Q j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)]
    (a : X →ₗ[k] Y) (b : Y →ₗ[k] Z)
    (u : ∀ j, P j →ₗ[k] Q j) (v : ∀ j, Q j →ₗ[k] D j)
    (r : ∀ j, X →ₗ[k] P j) (s : ∀ j, Y →ₗ[k] Q j) (t : ∀ j, Z →ₗ[k] D j)
    (comm₁ : ∀ j x, s j (a x) = u j (r j x))
    (comm₂ : ∀ j y, t j (b y) = v j (s j y))

theorem surjective_of_representatives
    (lift : ∀ w : ∀ j, Q j, (∀ j, v j (w j) = 0) →
      ∃ (y : Y) (c : ∀ j, P j), b y = 0 ∧ ∀ j, s j y - u j (c j) = w j) :
    Function.Surjective (restriction a b u v r s t comm₁ comm₂) := by
  intro z
  choose w hw using fun j => (image (u j) (v j)).mkQ_surjective (z j)
  obtain ⟨x,c,hx,hc⟩ := lift (fun j => (w j).val) (fun j => (w j).property)
  let y : LinearMap.ker b := ⟨x,hx⟩
  refine ⟨(image a b).mkQ y,?_⟩
  funext j
  rw [← hw j]
  let B := image (u j) (v j)
  change B.mkQ (onCycles b v s t comm₂ j y) = B.mkQ (w j)
  rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq]
  refine ⟨c j,?_⟩
  change u j (c j) = s j x - (w j).val
  rw [← hc,sub_sub_cancel]

end Cohomology

/-- A family of local 2-cocycles gives the compact 3-cocycle (0,w).
A primitive of this cocycle supplies a global 2-cocycle representing
the prescribed local classes. -/
theorem surjective_of_compactH3 (h : Subsingleton (CompactH3 G)) :
    Function.Surjective (restrictionH2 G) := by
  apply Cohomology.surjective_of_representatives (globalD G 1) (globalD G 2)
    (fun v => localD G v 1) (fun v => localD G v 2) (fun v => res G v 1)
    (fun v => res G v 2) (fun v => res G v 3) (fun v => res_comm G v 1)
    (fun v => res_comm G v 2)
  intro w hw
  have dz : compactD G 2 (0,w) = 0 := by
    refine Prod.ext (map_zero (globalD G 3)) ?_
    funext v
    change res G v 3 0 - localD G v 2 (w v) = 0
    rw [map_zero,hw v,sub_zero]
  obtain ⟨⟨a,c⟩,ha⟩ := vanishes_of_subsingleton h _ dz
  exact ⟨a,c,congrArg Prod.fst ha,fun v => congrFun (congrArg Prod.snd ha) v⟩

open Frobenius ResidualRows
variable {R W Γ ι : Type*} [CommRing R] [StarRing R] [Algebra k R]
    [AddCommGroup W] [Module R W] [Group Γ] [StarRing k]
    {f : Translation.Form R W} {c : Cochain f Γ ι} {π : Λ →* Γ}
    {f₀ : Translation.Form k V} (red : JetReduction c π f₀ L)
    [Finite W] {σ : Γ}

include red in
/-- Surjectivity of Frobenius minus one descends through the
coefficient quotient. Finiteness gives injectivity on that quotient. -/
theorem fixed_of_mark (onto : Function.Surjective π) (hs : c.Silent σ)
    (x : V) (hx : ∀ g, L g x = x) : x = 0 := by
  obtain ⟨g,rfl⟩ := onto σ
  letI : Finite V := Finite.of_surjective red.p red.surj
  have h : Function.Surjective (fun y => L g y - y) := by
    intro y
    obtain ⟨z,rfl⟩ := red.surj y
    obtain ⟨u,rfl⟩ := hs.2.2 z
    exact ⟨red.p u,by rw [map_sub,red.act]⟩
  apply (Finite.injective_iff_surjective.mpr h)
  simp [hx g]

include red in
theorem surjective_of_mark (onto : Function.Surjective π) (hs : c.Silent σ)
    (pt : TopDuality G) : Function.Surjective (restrictionH2 G) :=
  surjective_of_compactH3 G (compactH3_vanish G (fixed_of_mark red onto hs) pt)

end Selmer.ContinuousTail
#print axioms Selmer.ContinuousTail.compactD_comp
#print axioms Selmer.ContinuousTail.surjective_of_mark
