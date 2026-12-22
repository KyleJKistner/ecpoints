import Bridge.ProcyclicTiltFourierDirection

/-!
# Exact parameterization by the generators of the original inertia order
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

local notation "W" => Sampling.Cyclic p (n+1)
local notation "N" => p.val ^ (n+1)
local notation "D" => push p d j T ι

def unit : Sampling.Cyclic p (n+1) := Multiplicative.ofAdd 1

theorem unit_order : orderOf (unit p n) = (N) := by
  rw [unit,orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one]

def directions : Finset (W) := generators (Subgroup.zpowers (unit p n))

def mark (a : Sampling.Cyclic p (n+1)) (v : Reading p (j+1) T) : Reading p (d+1) T :=
  (D) v ^ a.toAdd.val

include hj in
theorem mark_pow (r : ℕ) (v : Reading p (j+1) T) :
    mark p d j n T ι ((unit p n)^r) v = (D) v ^ r := by
  have hv : v ^ (N) = 1 := by
    funext i
    rw [Pi.pow_apply,Pi.one_apply]
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [← Sampling.cyclic_card p (n+1)]
    have h := orderOf_dvd_natCard (v i)
    rw [Sampling.cyclic_card] at h
    exact h.trans (by rw [Sampling.cyclic_card]; exact pow_dvd_pow _ (Nat.succ_le_succ hj))
  have h : (D) v ^ (N) = 1 := by rw [← map_pow,hv,map_one]
  rw [mark,unit,toAdd_pow]
  change (D) v ^ (r • (1 : ZMod (N))).val = _
  rw [nsmul_eq_mul,mul_one,ZMod.val_natCast]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) h

include hj in
theorem mark_unit (v : Reading p (j+1) T) : mark p d j n T ι (unit p n) v = (D) v := by
  simpa only [pow_one] using mark_pow p d j n T ι hj 1 v

variable {q : Nat.Primes} (div : p.val ^ (n+1) ∣ q.val - 1)

include H hj div inj in
theorem attained (g : Generator C) :
    ∃ a ∈ directions p n, mark p d j n T ι a
      (canonical p j T ((pow_dvd_pow _ (Nat.succ_le_succ hj)).trans div)) =
      tameReading p d π T (q,g.val) := by
  obtain ⟨b,hb⟩ := canonical_mark p d j n π T ι inj H hj div
  have hm : g.val ∈ Subgroup.zpowers b.val := b.property.symm ▸ g.mem
  obtain ⟨m,hm : b.val ^ m = g.val⟩ := mem_powers_iff_mem_zpowers.mpr hm
  have co : m.gcd (orderOf b.val) = 1 := mem_zpowers_pow_iff.mp
    (by rw [hm,g.property]; exact b.mem)
  rw [H.order_eq] at co
  have hd : orderOf b.val ∣ q.val-1 := by rw [H.order_eq]; exact div
  refine ⟨unit p n ^ m,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · exact le_antisymm (Subgroup.zpowers_le_of_mem
      ((Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _))
      (Subgroup.zpowers_le_of_mem (mem_zpowers_pow_iff.mpr (by rw [unit_order]; exact co)))
  rw [← hm,tame_pow p d π T b.val hd,mark_pow p d j n T ι hj,hb]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.unit_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.mark_pow
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.mark_unit
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.attained
