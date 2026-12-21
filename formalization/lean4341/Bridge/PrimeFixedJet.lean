import Bridge.PrimeFixedDiagram
import Selmer.ProjectiveTablesRing

/-!
# The small jet diagram with constants at fixed places

An initial switch has zero infinitesimal component at each fixed
place. Both the prefix action and this vanishing can be arbitrary
at a place with silent residual condition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 4200

namespace ECPoints.Global.Prime.Excision.Constants
open Selmer Boundary ContinuousFibre Primitive ResidualRows
open Module Function PositiveQuotient ConstantPositive
open scoped Classical
variable {k R W V : Type*} [Field k] [CommRing R]
  [AddCommGroup W] [Module k W] [AddCommGroup V] [Module R V]
  {G : Type*} [Group G]
open Selmer.Bar

variable [StarRing R] [StarRing k]
  {S : Type*} {A : Sites G S} {N : G → Filter G} {O : ∀ v, A.D v → Filter (A.D v)}
  {χ : G →* R} {χ₀ : G →* k}
  {f : Translation.Form R V} {L : G →* Module.End R V}
  {f₀ : Translation.Form k W} {L₀ : G →* Module.End k W}

open Selmer.Frobenius Selmer.ProjectiveTables DualNumber TrivSqZeroExt
open scoped Selmer.Pairing
attribute [local instance] JetRing.finite jet_free jet_finite
variable [Algebra k R] {Γ ι : Type*} [Group Γ] {c : Cochain f Γ ι}
  (Q : Diagram A L₀ N O) (i : W →+ V)
  {π : G →* Γ} (lc : LC₁ N π) (dir : Direction Γ R)

omit [StarRing k] [Algebra k R] in
include lc in
theorem jet_lc (c : Cochain f Γ ι) : LC₁ N ((Jet.L c dir).comp π) :=
  fun g => (lc g).mono fun _ h => congrArg (Jet.L c dir) h

omit [StarRing k] [Algebra k R] in
theorem jet_fixed (base : Fixed Q i (c.L.comp π))
    (zero : ∀ v, (∀ g, dir.ψ (π (A.loc v g)) = 0) ∨ Q.pos v = Positive.silent _ _) :
    Fixed Q ((Jet.incl R).comp i) ((Jet.L c dir).comp π) := by
  intro v
  rcases base v with h|h
  · rcases zero v with u|u
    · left
      intro g x
      change Jet.incl R (i (L₀ (A.loc v g) x)) = Jet.L c dir (π (A.loc v g)) (Jet.incl R (i x))
      rw [h,Jet.L_incl,u,zero_smul,neg_zero]
      rfl
    · exact Or.inr u
  · exact Or.inr h

variable (fix : Fixed Q ((Jet.incl R).comp i) ((Jet.L c dir).comp π))

abbrev jet_diagram : Diagram A ((Jet.L c dir).comp π) N O :=
  diagram Q ((Jet.incl R).comp i) (jet_lc lc dir c) fix

variable (red : JetReduction c π f₀ L₀)
  (sm : ∀ a x, i (a • x) = algebraMap k R a • i x)
  (pair : ∀ x y, algebraMap k R (f₀.pair x y) = f.pair (i x) (i y))
  (scal : ∀ g, c.χ (π g) = algebraMap k R (χ₀ g))
  (nd : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
  (back : ∀ x, red.p (i x) = x)
  {n : ℕ} (nil : RingHom.ker red.ρ.toRingHom ^ n = ⊥)

def jet_family [Finite R] [Module.Free R V] [Module.Finite R V] (res : Short Q f₀ χ₀) :
    Chart.Family red.jet (JetRing.m red.ρ.toRingHom) (Jet.form f)
      ((Jet.chi c).comp π) f₀ χ₀ (jet_diagram Q i lc dir fix) Q := by
  refine family Q ((Jet.incl R).comp i) (jet_lc lc dir c) fix (algebraMap k R[ε])
    ?_ ?_ ?_ (Chart.Transition.jet red dir (MonoidHom.id _) nd scal)
      back (JetRing.nilpotent nil) res
  · intro a x
    apply Jet.ext
    · exact sm a x
    · change 0 = algebraMap k R a • (0 : V) + (0 : R) • i x
      simp
  · intro x y
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Jet.pair_incl,← pair]
    rfl
  · intro g
    exact congrArg (inl (M := R)) (scal g).symm

omit [StarRing R] [StarRing k] [Algebra k R] in
theorem keeps {H : Type*} (U : Submodule k (H → W))
    (x : H → V) (hx : x ∈ ConstantPositive.extend R (i.compLeft H) U) :
    (fun g => Jet.incl R (x g)) ∈
      ConstantPositive.extend R[ε] (((Jet.incl R).comp i).compLeft H) U := by
  refine span_map (algebraMap R R[ε]) ((Jet.incl R).compLeft H) ?_ ?_ x hx
  · intro r z
    funext g
    change Jet.incl R (r • z g) = algebraMap R R[ε] r • Jet.incl R (z g)
    apply Jet.ext <;> simp [algebraMap_eq_inl]
  · rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨x,rfl⟩

end ECPoints.Global.Prime.Excision.Constants

#print axioms ECPoints.Global.Prime.Excision.Constants.jet_family
#print axioms ECPoints.Global.Prime.Excision.Constants.keeps
