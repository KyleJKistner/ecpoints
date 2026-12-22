import Bridge.CommonHistoryRadical
import Bridge.CommonHistoryGenerator

/-!
# Compatibility of all radical labels under the same powering
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.FrobeniusAverage
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open IntermediateField

variable (p : Nat.Primes) (n k : ℕ) (hk : k ≤ n+1)
    (x y : BaseGal p n) (δ : GQ) (a : ℕ)
    (unit : (level p n δ).val = (a : ZMod (p.val ^ (n+1))))
    (rel : y.val = δ⁻¹ * x.val ^ a * δ)

include hk unit in
theorem transported_root (w : QB) (hw : w^(p.val ^ k) = 1) :
    δ w = w^a := by
  have ht : w^(p.val ^ (n+1)) = 1 := by
    obtain ⟨b,hb⟩ := pow_dvd_pow p.val hk
    rw [hb,pow_mul,hw,one_pow]
  rw [North.cycl_pow p δ ht]
  change w ^ (level p n δ).val.val = w^a
  rw [unit,ZMod.val_natCast]
  exact (pow_eq_pow_mod a ht).symm

include hk unit rel in
theorem ratio_conjugate (w : QB) {r : ℕ} (hw : w^(p.val ^ k) = (r:QB)) (hn : w ≠ 0) :
    y.val w / w = x.val w / w := by
  have hδ := transported_root p n k hk δ a unit _ (ratio_pow w hw hn x.val)
  apply δ.injective
  rw [hδ,map_div₀,rel,← AlgEquiv.mul_apply,← mul_assoc,← mul_assoc,mul_inv_cancel,
    one_mul,AlgEquiv.mul_apply]
  let f := rootChar (cut (level p n)) w (level_roots p n k hk) hw hn
  have he : (x.val ^ a) w / w = (x.val w / w)^a := by
    exact congrArg (fun z : rootsOfUnity (p.val ^ k) QB => (z.val:QB)) (map_pow f x a)
  rw [← he]
  have ht := (mem_fixingSubgroup_iff _ _).mp (x ^ a).property _
    (level_roots p n k hk _ (ratio_pow w hw hn δ))
  rw [map_div₀] at ht
  change (x.val ^ a) (δ w) / (x.val ^ a) w = δ w / w at ht
  have hg : (x.val ^ a) w ≠ 0 := (map_ne_zero _).mpr hn
  have hv : δ w ≠ 0 := (map_ne_zero _).mpr hn
  rw [div_eq_div_iff hg hn] at ht
  rw [div_eq_div_iff hv hn,ht,mul_comm]

include hk unit rel in
theorem labels_conjugate (B : Finset Nat.Primes) :
    Kummer.labels p n k hk B y = Kummer.labels p n k hk B x := by
  funext i
  apply Subtype.ext
  apply Units.ext
  rw [Kummer.labels_apply,Kummer.labels_apply]
  apply ratio_conjugate p n k hk x y δ a unit rel _ (Mode.root_pow p k i.val)
  intro h
  have e := Mode.root_pow p k i.val
  rw [h,zero_pow (pow_ne_zero _ p.property.ne_zero)] at e
  exact Nat.cast_ne_zero.mpr i.val.property.ne_zero e.symm

#print axioms labels_conjugate

end ECPoints.Conductor.HaarFinite.FrobeniusAverage
