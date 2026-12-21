import Bridge.PowerReplacementPrimeMode

/-!
# Normalizing a full projected pivot without losing its larger inertia degree

At a place in the full splitting progression, one generator of the
inertia type realizes the canonical character for the prescribed
quotient. It can depend on the place. The sum over generators uses
the same normalizer at all labels, and is independent of its lift.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (S : PrimeSet) (n : ℕ) (B : PrimeSet)
local notation "R" => Reading p (k+1) B

variable {q : Nat.Primes}

omit [Fintype G] in
theorem tame_pow (a : G) (ha : orderOf a ∣ q.val-1) (m : ℕ) :
    tameReading p k ℓ B (q,a ^ m) = tameReading p k ℓ B (q,a) ^ m := by
  have hm : orderOf (a ^ m) ∣ q.val-1 := (orderOf_pow_dvd (x := a) m).trans ha
  have he := Orientation.conductor.direct_eq q (a ^ m) hm
    ((Orientation.conductor.direct q a ha) ^ m)
    (by rw [MonoidHom.pow_apply,Orientation.direct_apply])
  unfold tameReading
  rw [dite_eq_left hm,dite_eq_left ha]
  funext v
  simp only [Pi.pow_apply,Orientation.factor,MonoidHom.comp_apply,he,MonoidHom.pow_apply,map_pow]

omit [Fintype G] in
theorem phase_pow (ψ : Frequency R) (a : G) (ha : orderOf a ∣ q.val-1) (m : ℕ) :
    phase p k ℓ B ψ q (a ^ m) = phase p k ℓ B ψ q a ^ m := by
  rw [phase,phase,tame_pow p k ℓ B a ha,ofMul_pow,AddChar.map_nsmul_eq_pow]

def canonical (split : p.val ^ (k+1) ∣ q.val-1) : R :=
  fun v => character split (loc v.val (frob v.val))

theorem generating_value (D : Orientation)
    (split : p.val ^ (k+1) ∣ q.val-1) {g : GQ} (gen : cycl₁ q g = D.gen q) :
    orderOf (character split g) = p.val ^ (k+1) := by
  apply Nat.dvd_antisymm
  · exact (orderOf_dvd_natCard _).trans (dvd_of_eq (ECPoints.PowerLocal.Pivot.target_card p k))
  obtain ⟨m,hm⟩ := mem_powers_iff_mem_zpowers.mpr
    (D.spans q (cycl₁ q (loc q (tau q))))
  have h : character split g ^ m = Multiplicative.ofAdd (1 : ZMod (p.val ^ (k+1))) := by
    rw [← map_pow]
    exact (agrees split (h := loc q (tau q)) (by rw [map_pow,gen]; exact hm)).trans
      (Multiplicative.toAdd.injective (tame_value split))
  have hd := orderOf_pow_dvd (x := character split g) m
  rw [h,orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one] at hd
  exact hd

variable (H : InertiaType ℓ C n k) (hk : k ≤ n)
  (div : p.val ^ (n+1) ∣ q.val-1)

include H hk div in
theorem canonical_generator :
    ∃ a : Generator C, tameReading p k ℓ B (q,a.val) =
      canonical p k B ((pow_dvd_pow _ (Nat.succ_le_succ hk)).trans div) := by
  have hs : p.val ^ (k+1) ∣ q.val-1 :=
    (pow_dvd_pow _ (Nat.succ_le_succ hk)).trans div
  obtain ⟨i,_,hi⟩ := North.cycl₁_onto_inertia q (Orientation.conductor.gen q)
  have ho := generating_value p k Orientation.conductor hs hi
  obtain ⟨x,hx⟩ := H.onto_direction ⟨_,ho⟩
  change ℓ x.val = character hs (loc q i) at hx
  let a : Generator C := ⟨x.val,H.generates x.property (hx ▸ ho)⟩
  refine ⟨a,?_⟩
  have hd : orderOf a.val ∣ q.val-1 := by rw [H.order_eq]; exact div
  rw [tameReading,dite_eq_left hd]
  funext v
  obtain ⟨m,hm⟩ := Orientation.conductor.spans q (cycl₁ q (loc v.val (frob v.val)))
  change ℓ (Orientation.conductor.direct q x.val hd (cycl₁ q (loc v.val (frob v.val)))) =
    character hs (loc v.val (frob v.val))
  rw [← hm,map_zpow,Orientation.direct_apply,map_zpow,hx,← map_zpow]
  apply agrees
  rw [map_zpow,hi]
  exact hm

include H hk div in
theorem canonical_sum (ψ : Frequency R) :
    let z := ψ (Additive.ofMul
      (canonical p k B ((pow_dvd_pow _ (Nat.succ_le_succ hk)).trans div)))
    (∑ g ∈ generators C, phase p k ℓ B ψ q g) =
      (if z = 1 then ((p.val ^ (n+1) : ℕ) : ℂ) else 0) -
      (if z ^ p.val = 1 then ((p.val ^ n : ℕ) : ℂ) else 0) := by
  obtain ⟨a,ha⟩ := canonical_generator p k ℓ n B H hk div
  have hd : orderOf a.val ∣ q.val-1 := by rw [H.order_eq]; exact div
  have h := generator_sum a.val p (H.order_eq a) _ (phase_pow p k ℓ B ψ a.val hd)
  rw [a.property] at h
  simp only [phase,ha] at h
  exact h

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.phase_pow
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.generating_value
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.canonical_generator
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.canonical_sum
