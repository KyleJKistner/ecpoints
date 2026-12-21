import Bridge.PowerReplacementPrimeError
import Bridge.ProcyclicSamplingGood

/-!
# A bounded product for one Kummer mode and the linear field

Surjectivity for all radical coordinates implies surjectivity after
recording just one character, with its actual image. At good places
outside the coefficient prime the required disjointness holds even
for p = 3.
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

open ECPoints.Curve.Record
open Module IntermediateField
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n) (u : Nat.Primes → ℕ)
local notation "χ₀" => Mode.character p (k+1) B u n (Nat.succ_le_succ hk)
local notation "L₀" => Kummer.linearField E p n
local notation "M₀" => Mode.field p (k+1) B u (Kummer.linearField E p n)
local notation "Γ₀" => LinearImage E p n

def modePair : BaseGal p n →* (Γ₀) × (χ₀).range :=
  (special E p n).rangeRestrict.prod (χ₀).rangeRestrict

local notation "Π₀" => (modePair E p k n B hk u)

theorem character_ext {a b : BaseGal p n}
    (h : Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B a =
      Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B b) :
    (χ₀) a = (χ₀) b := by
  apply Subtype.ext
  apply Units.ext
  rw [Mode.character_eq,Mode.character_eq,Mode.value,Mode.value]
  refine Finset.prod_congr rfl fun i hi => ?_
  have e := congrArg (fun z : rootsOfUnity (p.val ^ (k+1)) QB => (z.val : QB))
    (congrFun h ⟨i,hi⟩)
  exact congrArg (fun r => r ^ u i) e

theorem mode_onto (odd : 3 ≤ p.val)
    (dis : Kummer.common E p n (k+1) B = cut (level p n)) :
    Function.Surjective (Π₀) := by
  rintro ⟨a,⟨_,g,rfl⟩⟩
  obtain ⟨b,hb⟩ :=
    (common_iff_product E p n (k+1) (Nat.succ_le_succ hk) B odd).mp dis
      (a,Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B g)
  have he := congrArg Prod.fst hb
  have hv := congrArg Prod.snd hb
  exact ⟨b,Prod.ext he
    (Subtype.ext (character_ext p k n B hk u (a := b) (b := g) hv))⟩

theorem mode_good (odd : 3 ≤ p.val)
    (good : ∀ v ∈ B, v ≠ p ∧ Ramification.Good E v) :
    Function.Surjective (Π₀) :=
  mode_onto E p k n B hk u odd
    (common_good E p n (k+1) (Nat.succ_le_succ hk) B odd good)

theorem character_one (g : BaseGal p n) :
    (χ₀) g = 1 ↔ Mode.value p (k+1) B u g.val = 1 := by
  rw [Subtype.ext_iff,Units.ext_iff,Mode.character_eq,Subgroup.coe_one,Units.val_one]

theorem character_fixed (g : BaseGal p n) :
    (χ₀) g = 1 ↔ g.val (Mode.radical p (k+1) B u) = Mode.radical p (k+1) B u := by
  rw [character_one p k n B hk u,Mode.value_eq,div_eq_iff (Mode.radical_ne _ _ _ _),one_mul]

theorem mode_ker : (Π₀).ker = (M₀).fixingSubgroup.subgroupOf (BaseGal p n) := by
  ext g
  rw [Subgroup.mem_subgroupOf,Mode.field,fixing_root,MonoidHom.mem_ker,modePair,
    MonoidHom.prod_apply,Prod.ext_iff,Subtype.ext_iff,Subtype.ext_iff]
  change (special E p n g = 1 ∧ (χ₀) g = 1) ↔ _
  rw [character_fixed p k n B hk u,← MonoidHom.mem_ker,Kummer.special_ker]
  rfl

theorem mode_degree (sur : Function.Surjective (Π₀)) :
    finrank ℚ (M₀) = Nat.totient (p.val ^ (n+1)) *
      (Nat.card (Γ₀) * modeSize p k n B hk u) := by
  let _ := (cut_galois _ (level_lc p n)).1
  have h : cut (level p n) ≤ (M₀) :=
    (Kummer.linear_le E p n).trans (Mode.le_field _ _ _ _ _)
  rw [← over_mul h,Record.level_degree,Nat.totient_prime_pow_succ p.property,relative_index,
    Subgroup.relIndex,← mode_ker E p k n B hk u,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr sur,Subgroup.card_top,Nat.card_prod]
  rfl

include hk in
theorem mode_galois : IsGalois ℚ (M₀) := by
  let _ : IsGalois ℚ (L₀) :=
    (cut_galois _ (joint_lc E p _ (level_lc p n))).2
  exact root_galois _ _ (fun _ h => Kummer.linear_le E p n
    (level_roots p n (k+1) (Nat.succ_le_succ hk) _ h))
    (Mode.radical_pow p (k+1) B u) (Mode.radical_ne p (k+1) B u)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.mode_good
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.mode_ker
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.mode_degree
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.mode_galois
