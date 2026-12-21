import Bridge.HaarFiniteMarkedRedraw

/-!
# Recovering the silent interval and its generator from the restored mark

The source boxes of two silent replacements can have different conductor
bounds. Their restored marks recover every reduced tame label.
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

theorem same_sites {U : PrimeSet} {Y Z : ℝ} {a : Sample G U Y} {b : Sample G U Z}
    (values : ∀ q, Split.value a q = Split.value b q) :
    silentSites X a w C = silentSites X b w C := by
  ext i
  simp only [mem_silentSites,← Split.value_ne_one_iff,values]

theorem same_value (y : A.Fiber) (z : B.Fiber)
    (eq : (f₀) y = (f₁) z) (q : Nat.Primes) :
    Split.value y.val q = Split.value z.val q := by
  by_cases h : q ∈ ({p} ∪ S : PrimeSet)
  · rw [Split.value_off _ (fun hy => Split.outside y.val hy h),
      Split.value_off _ (fun hz => Split.outside z.val hz h)]
  rw [← (markFiber_reads p S hp hG φ A y).value q h,
      ← (markFiber_reads p S hp hG ψ B z).value q h,eq]

theorem same_first (y : A.Fiber) (z : B.Fiber)
    (eq : (f₀) y = (f₁) z) : A.first.val = B.first.val := by
  have h := A.first_fixed y
  rw [same_sites (w := w) (C := C) (X := X) (same_value p S hp hG A B y z eq)] at h
  exact h.unique (B.first_fixed z)

theorem pair_inside (y : A.Fiber) {q : Nat.Primes} (hq : interval X A.first.val q) :
    Split.value y.val q = if q = (A.pair y).1 then (A.pair y).2 else 1 := by
  by_cases e : q = (A.pair y).1
  · rw [ite_eq_left e,e]
    exact (A.pair_spec y).2.2.1
  rw [ite_eq_right e]
  apply Split.value_off
  intro h
  exact e (congrArg Prod.fst (A.pair_eq y h hq)).symm

theorem pair_outside (y : A.Fiber) {q : Nat.Primes} (hq : ¬interval X A.first.val q) :
    Split.value y.val q = Split.value (reduced S (markedCoordinates p hp hG φ)) q := by
  have h := A.box.value_fixed_test A.base A.first y
    (fun u => ¬interval X A.first.val u)
    (fun _ hz hn => hn (A.pairs_iff.mp hz).1) hq
  rwa [A.base_build] at h

theorem match_pair (he : A.first.val = B.first.val) (y : A.Fiber) :
    ∃ z : B.Fiber, A.pair y = B.pair z := by
  have hz : A.pair y ∈ intervalPairs G ({p} ∪ S) X B.first.val
      (fun _ g => Subgroup.zpowers g = C) := by
    rw [← he]
    exact (A.equiv y).val.property
  let z₀ : Subtype B.WidthZero := ⟨⟨A.pair y,hz⟩,(A.pair_spec y).2.2.2.1⟩
  refine ⟨B.equiv.symm z₀,?_⟩
  unfold Box.Silent.pair
  rw [Equiv.apply_symm_apply]
  rfl

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.same_sites
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.same_value
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.same_first
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.pair_inside
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.pair_outside
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.match_pair
