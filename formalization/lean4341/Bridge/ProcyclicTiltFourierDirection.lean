import Bridge.PowerReplacementProjectedMode

/-!
# Orientations when the projected inertia has any positive order
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open Filter Finset
open scoped Topology Classical



open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 190000

variable {G : Type} [CommGroup G] [Fintype G] (p : Nat.Primes)
    (d j n : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    {C : Subgroup G} (T : PrimeSet)
    (ι : Sampling.Cyclic p (j+1) →* Sampling.Cyclic p (d+1))
    (inj : Function.Injective ι)
    (H : InertiaType π C n j) (hj : j ≤ n)
local notation "V" => Reading p (j+1) T
local notation "U" => Reading p (d+1) T

def push : Reading p (j+1) T →* Reading p (d+1) T where
  toFun v := fun i => ι (v i)
  map_one' := funext fun _ => map_one ι
  map_mul' _ _ := funext fun _ => map_mul ι _ _

omit [Fintype G] in
include H in
theorem inclusion :
    ∃ f : Sampling.Cyclic p (j+1) →* Sampling.Cyclic p (d+1), Function.Injective f := by
  let e : Sampling.Cyclic p (j+1) ≃* (C.map π) :=
    mulEquivOfCyclicCardEq ((Sampling.cyclic_card p _).trans H.image.symm)
  exact ⟨(C.map π).subtype.comp e.toMonoidHom,Subtype.val_injective.comp e.injective⟩

variable {q : Nat.Primes} (div : p.val ^ (n+1) ∣ q.val - 1)

include H hj div inj in
theorem canonical_mark :
    ∃ a : Generator C, tameReading p d π T (q,a.val) =
      push p d j T ι (canonical p j T ((pow_dvd_pow _ (Nat.succ_le_succ hj)).trans div)) := by
  have hs : p.val ^ (j+1) ∣ q.val-1 := (pow_dvd_pow _ (Nat.succ_le_succ hj)).trans div
  obtain ⟨i,_,hi⟩ := North.cycl₁_onto_inertia q (Orientation.conductor.gen q)
  have ho : orderOf (ι (character hs (loc q i))) = p.val ^ (j+1) := by
    rw [orderOf_injective ι inj]
    exact generating_value p j Orientation.conductor hs hi
  obtain ⟨x,hx⟩ := H.onto_direction ⟨_,ho⟩
  change π x.val = ι (character hs (loc q i)) at hx
  let a : Generator C := ⟨x.val,H.generates x.property (hx ▸ ho)⟩
  refine ⟨a,?_⟩
  have hd : orderOf a.val ∣ q.val-1 := by rw [H.order_eq]; exact div
  rw [tameReading,dite_eq_left hd]
  funext v
  obtain ⟨m,hm⟩ := Orientation.conductor.spans q (cycl₁ q (loc v.val (frob v.val)))
  change π (Orientation.conductor.direct q x.val hd (cycl₁ q (loc v.val (frob v.val)))) =
    ι (character hs (loc v.val (frob v.val)))
  rw [← hm,map_zpow,Orientation.direct_apply,map_zpow,hx,← map_zpow,← map_zpow]
  apply congrArg ι
  apply agrees
  rw [map_zpow,hi]
  exact hm

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.push
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.inclusion
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.canonical_mark
