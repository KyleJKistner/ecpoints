import Bridge.ProcyclicTiltSiteRead
import Bridge.HaarFiniteJetTame

/-!
# The restored first-site fibres form disjoint cells in marked space
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (S : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {X : ℝ} {w : Nat.Primes → ℕ} {C : Subgroup G}
    {φ ψ : ↥(MarkedSpace G X)}
    (A : Box.Silent X (reduced S (markedCoordinates p hp hG φ)) w C)
    (B : Box.Silent X (reduced S (markedCoordinates p hp hG ψ)) w C)

local notation "f₀" => markFiber p S hp hG φ A
local notation "f₁" => markFiber p S hp hG ψ B


theorem wild (u y : A.Fiber) (g : GLoc p) (hg : g ∈ inertia p) :
    ((f₀) y).val.val (loc p g) = ((f₀) u).val.val (loc p g) :=
  (redrawn_wild S (markedCoordinates p hp hG φ) y.val g hg).trans
    (redrawn_wild S (markedCoordinates p hp hG φ) u.val g hg).symm

theorem excluded (u y : A.Fiber) (q : Nat.Primes) (hs : q ∈ S) (ne : q ≠ p) :
    Tame.read ((f₀) y).val.val q = Tame.read ((f₀) u).val.val q :=
  (redrawn_excluded S (markedCoordinates p hp hG φ) y.val hs ne).trans
    (redrawn_excluded S (markedCoordinates p hp hG φ) u.val hs ne).symm

theorem restored_eq (u : A.Fiber) (v : B.Fiber) (common : (f₀) u = (f₁) v)
    (y : A.Fiber) (z : B.Fiber) (pair : A.pair y = B.pair z) :
    (f₀) y = (f₁) z := by
  have he := same_first p S hp hG A B u v common
  have hu := (markFiber_reads p S hp hG φ A y).lc
  have hv := (markFiber_reads p S hp hG ψ B z).lc
  apply Subtype.ext
  apply Subtype.ext
  apply HaarFinite.inertia_ext _ _ hu hv
  intro q
  by_cases ne : q = p
  · subst q
    intro g hg
    rw [wild p S hp hG A u y g hg,wild p S hp hG B v z g hg,common]
  apply same_on_inertia p q ne hG hu hv
  by_cases hs : q ∈ S
  · rw [excluded p S hp hG A u y q hs ne,excluded p S hp hG B v z q hs ne,common]
  have hout : q ∉ ({p} ∪ S : PrimeSet) := by simp [ne,hs]
  rw [(markFiber_reads p S hp hG φ A y).value _ hout,
    (markFiber_reads p S hp hG ψ B z).value _ hout]
  by_cases h : interval X A.first.val q
  · rw [pair_inside p S hp hG A y h,pair_inside p S hp hG B z (he ▸ h),pair]
  · have ee := same_value p S hp hG A B u v common q
    have h' : ¬ interval X B.first.val q := he ▸ h
    rw [pair_outside p S hp hG A u h,pair_outside p S hp hG B v h'] at ee
    rwa [pair_outside p S hp hG A y h,pair_outside p S hp hG B z h']

theorem contained (u : A.Fiber) (v : B.Fiber) (common : (f₀) u = (f₁) v) :
    Set.range (f₀) ⊆ Set.range (f₁) := by
  rintro _ ⟨y,rfl⟩
  obtain ⟨z,hz⟩ := match_pair p S hp hG A B (same_first p S hp hG A B u v common) y
  exact ⟨z,(restored_eq p S hp hG A B u v common y z hz).symm⟩

theorem range_eq (meet : (Set.range (f₀) ∩ Set.range (f₁)).Nonempty) :
    Set.range (f₀) = Set.range (f₁) := by
  obtain ⟨x,⟨u,hu⟩,⟨v,hv⟩⟩ := meet
  exact Set.Subset.antisymm (contained p S hp hG A B u v (hu.trans hv.symm))
    (contained p S hp hG B A v u (hv.trans hu.symm))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.wild
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.excluded
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.restored_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.contained
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.range_eq
