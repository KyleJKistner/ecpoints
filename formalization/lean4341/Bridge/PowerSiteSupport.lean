import Bridge.PowerSiteArithmetic
import Bridge.PowerBadConductor

/-!
# The active sites use only the original conductor

There is no cost for a new exceptional field bound after selecting the
first silent site. Every factor of the active product divides the
reduced conductor. The removed places and the wild cost remain intact.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] [Fintype G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G}
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    {X : ℝ} (φ : ↥(MarkedSpace G X))

local notation "B" => activeSites E p T hp hG k ℓ φ

theorem active_product_dvd :
    (∏ q ∈ B, q.val) ∣ kwConductor (fixedField φ.val) := by
  let y := markedCoordinates p hp hG φ
  have h : (∏ q ∈ B, q.val) ∣ (reduced T y).1.val := by
    have inj : Set.InjOn (fun q : Nat.Primes => q.val) (B : Set Nat.Primes) :=
      fun _ _ _ _ e => Subtype.ext e
    have he := Finset.prod_image (f := fun a : ℕ => a) inj
    rw [← he]
    apply Finset.prod_primes_dvd
    · intro a ha
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
      exact Nat.prime_iff.mp q.property
    · intro a ha
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
      have live := ((mem_candidates (MarkedData.width E p) ℓ (reduced T y) q).mp hq).2
      exact (support_iff_dvd (reduced T y) q).mp
        ((Split.value_ne_one_iff _ q).mp (fun e => live (by rw [e,map_one])))
  have hh := reduced_conductor T y
  rw [show realize y = _ from realize_marked p hp hG φ] at hh
  change kwConductor (fixedField φ.val) =
    cost y.1 * Split.modulus (Split.chosen (Split.record T y.2)) * (reduced T y).1.val at hh
  rw [hh]
  exact dvd_mul_of_dvd_right h _

theorem active_product_le : ((∏ q ∈ B, q.val : ℕ) : ℝ) ≤ X := by
  obtain ⟨m,hm,hk⟩ := HaarFinite.Patching.marked_kw p hp hG φ.val
  have h : 0 < kwConductor (fixedField φ.val) ∧
      fixedField φ.val ≤ cyclotomicSubfield (kwConductor (fixedField φ.val)) :=
    Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ fixedField φ.val ≤ cyclotomicSubfield d})
      ⟨m,hm,hk⟩
  exact (Nat.cast_le.mpr (Nat.le_of_dvd h.1 (active_product_dvd E p T hp hG k ℓ φ))).trans
    φ.property

theorem active_widths (q : Nat.Primes) (hq : q ∈ B) :
    q ∉ ({p} ∪ T : PrimeSet) ∧ 0 < MarkedData.width E p q :=
  ⟨candidate_outside _ _ _ hq,((mem_candidates _ _ _ q).mp hq).1⟩

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.active_product_dvd
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.active_product_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.active_widths
