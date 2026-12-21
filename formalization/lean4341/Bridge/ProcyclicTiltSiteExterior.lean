import Bridge.HaarFiniteSiteReading
import Bridge.ProcyclicTiltFixed
import Bridge.ProcyclicTiltProjection

/-!
# Projecting the actual silent draw to the exterior

The varying position has width zero. At every positive-width site
outside the excluded set even the full inertia type is fixed.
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
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ} {C : Subgroup G} (φ : ↥(MarkedSpace G X))
    (A : Box.Silent X (reduced S (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

local notation "f₀" => markFiber p S hp hG φ A
local notation "J₀" => activeSites E p S hp hG d π φ

theorem type_eq (y : A.Fiber) {q : Nat.Primes}
    (outside : q ∉ ({p} ∪ S : PrimeSet)) (pos : 0 < MarkedData.width E p q) :
    inertiaType φ.val q = inertiaType ((f₀) y).val q := by
  have ne : q ≠ p := fun e => outside (mem_union_left _ (mem_singleton.mpr e))
  rw [inertiaType,inertiaType,marked_reduced_inertia p S hp hG φ outside,
    marked_inertiaImage_eq,inertia_eq_zpowers_read p q ne hG _ (marked_lc _),
    (markFiber_reads p S hp hG φ A y).value q outside,A.positive_value y pos]

variable (U : Set Nat.Primes)
local notation "I₀" => exterior p d π E S U (Subtype.val φ) hp

include hG hb in
theorem exterior_subset {q : Nat.Primes} (hq : q ∈ (I₀)) : q ∈ (J₀) := by
  have ha := ((mem_exterior p d π E S U hp φ.val).mp hq).1
  have hs := exterior_out p d π E S U hp φ.val hq
  change q ∈ (↑(J₀) : Set Nat.Primes)
  rw [← active_candidates E p S hp hG d π hb φ]
  exact ⟨ha,hs⟩

include hb in
theorem unchanged (y : A.Fiber) :
    (I₀) = exterior p d π E S U ((f₀) y).val hp := by
  have eq := active_fixed E p S hp hG d π hb A y (markFiber_reads p S hp hG φ A y)
  ext q
  rw [mem_exterior,mem_exterior]
  by_cases hq : q ∈ S
  · simp [hq]
  by_cases he : q = p
  · subst q
    exact iff_of_false (fun h => h.1.1 (.inl rfl)) (fun h => h.1.1 (.inl rfl))
  have hs : q ∉ ({p} ∪ S : PrimeSet) := by simp [he,hq]
  have hh := Set.ext_iff.mp eq q
  simp only [Set.mem_sdiff,mem_coe,hs,not_false_eq_true,and_true] at hh
  rw [hh]

def select (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet)) :
    Projection (Reading p (d+1) (J₀)) (Reading p (d+1) (I₀)) :=
  by
    let i : ↥(I₀) → ↥(J₀) := fun v =>
      ⟨v.val,exterior_subset p d π E S hp hG hb φ U v.property⟩
    have hi : Function.Injective i :=
      fun _ _ e => Subtype.ext (congrArg (fun z : ↥(J₀) => z.val) e)
    let f : Reading p (d+1) (J₀) →* Reading p (d+1) (I₀) :=
      { toFun z := z ∘ i
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    exact Projection.quotient f
      (fun y => ⟨Function.extend i y (fun _ => 1), funext (hi.extend_apply y (fun _ => 1))⟩)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.type_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.exterior_subset
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.unchanged
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.select
