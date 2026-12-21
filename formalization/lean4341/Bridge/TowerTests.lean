import Selmer.TowerBaseline
import Selmer.RowsPlaces

/-!
# Two tests for the full divisible layer

A compact decomposition group and a primary coefficient group make
every continuous class power torsion. Vanishing on the first kernel
therefore implies vanishing on the entire discrete module. At the
other places, a test on cocycles transports along equality of actions.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.TowerTests
open Selmer Primitive Bar Boundary ContinuousFibre FibreSubgroup KummerPreimage
open SwitchRing Filter

section Zero
variable {J k D Y V : Type*} [CommRing J] [Field k] [Group D]
  [AddCommGroup Y] [Module J Y] [AddCommGroup V] [Module k V]
  {L : D →* Module.End k V} {H : D →* Module.End J Y}
  {N : D → Filter D} {π : J} {ρ : J →+* k}

theorem first_zero (h : Subsingleton (ResidualRows.PlaceH1 L N)) (x : H1 L N) :
    x = 0 := by
  obtain ⟨z,rfl⟩ := (boundaries L N).mkQ_surjective x
  let u : ResidualRows.placeCycles L N := ⟨z.val,z.property.1,z.property.2⟩
  obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero (ResidualRows.placeBoundaries L N)).mp
    (show Submodule.Quotient.mk u = 0 from h.elim _ _)
  exact (class_zero z).mpr ⟨a,ha.symm⟩

theorem vanish (X : GlobalTorsion.Sequence ρ π L H)
    (comp : Wild.Compact N) (primary : ∀ y : Y, ∃ n : ℕ, π ^ n • y = 0)
    (orb : GlobalTorsion.Orbits H N) (h : Subsingleton (ResidualRows.PlaceH1 L N))
    (x : H1 H N) : x = 0 := by
  have cancel (y : H1 H N) (hy : π • y = 0) : y = 0 := by
    obtain ⟨a,rfl⟩ := (X.mapH_image orb y).mpr hy
    rw [first_zero h a,map_zero]
  obtain ⟨z,rfl⟩ := (boundaries H N).mkQ_surjective x
  obtain ⟨n,hn⟩ := Wild.bounded comp primary (b := z.val) z.property.1
  have eq : π ^ n • (boundaries H N).mkQ z = 0 := by
    rw [← map_smul,show π ^ n • z = 0 from Subtype.ext (funext hn),map_zero]
  clear hn
  induction n with
  | zero => rwa [pow_zero,one_smul] at eq
  | succ n ih =>
    rw [pow_succ',mul_smul] at eq
    exact ih (cancel _ eq)
end Zero

section Change
variable {J D Y : Type*} [CommRing J] [Group D] [AddCommGroup Y] [Module J Y]
  {H H' : D →* Module.End J Y} {N : D → Filter D}

theorem transport (e : H = H') (P : Submodule J (H1 H N)) (test : (D → Y) → Prop)
    (known : ∀ z : cycles H N, (boundaries H N).mkQ z ∈ P ↔ test z.val)
    (z : cycles H' N) : (boundaries H' N).mkQ z ∈ (e ▸ P : Submodule J (H1 H' N)) ↔
      test z.val := by
  subst H'
  exact known z

theorem all_test {A : Type*} [AddCommGroup A] (M : D →* AddMonoid.End A)
    (i : Y →+ A) (act : ∀ g x, i (H g x) = M g (i x))
    (h : ∀ x : H1 H N, x = 0) (P : Submodule J (H1 H N))
    (z : cycles H N) : (boundaries H N).mkQ z ∈ P ↔ Principal M (i ∘ z.val) := by
  refine iff_of_true ?_ ?_
  · rw [h ((boundaries H N).mkQ z)]
    exact P.zero_mem
  · obtain ⟨x,hx⟩ := (class_zero z).mp (h _)
    refine ⟨i x,?_⟩
    rw [← hx]
    funext g
    rw [Function.comp_apply,delta,d0,map_sub,act]
end Change

section Fixed
variable {R G Γ I S J Y W k : Type*} [CommRing R] [CommGroup G] [Group Γ]
  [Fintype I] [DecidableEq I] [CommRing J] [AddCommGroup Y] [Module J Y]
  [Field k] [AddCommGroup W] [Module k W]
  {a : Γ →* Matrix I I R} {ν : Γ →* G} {L₀ : Γ →* Module.End k W}
  {π : J} {m : ℕ} {fJ : J →+* R} {N : Γ → Filter Γ}
  {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  {Q : FixedDiagram A N O a ν} {D : Layers a ν L₀ N π m fJ Y}

theorem fixed_test (P : Baseline Q D) (ψ : G →* J) (v : S)
    (fixed : ∀ g, ν (A.loc v g) = 1)
    (test : (A.D v → Y) → Prop)
    (known : ∀ z : cycles (D.action.comp (A.loc v)) (O v),
      (boundaries _ _).mkQ z ∈ P.retained v fixed ↔ test z.val)
    (z : cycles ((D.twisted ψ).comp (A.loc v)) (O v)) :
    (boundaries _ _).mkQ z ∈ P.places ψ v ↔ test z.val := by
  rw [Baseline.places,dite_eq_left fixed]
  exact transport (D.unchanged ψ (A.loc v) fixed) _ test known z
end Fixed

end ECPoints.Global.TowerTests

#print axioms ECPoints.Global.TowerTests.vanish
#print axioms ECPoints.Global.TowerTests.all_test
#print axioms ECPoints.Global.TowerTests.fixed_test
