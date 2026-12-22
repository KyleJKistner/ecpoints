import Bridge.PowerReplacementRationalPlane
import Bridge.PowerReplacementSparseMode

/-!
# The single-radical splitting subgroup

The subgroup of Gal(M/ℚ) fixing both the cyclotomic base and the
single mode embeds in SL₂ via the actual residual representation.
A silent mode is precisely a member of this subgroup whose pth power
is nontrivial. This works even when the radical and linear fields meet.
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

open ECPoints.Exclusion.PrimeIdeals ECPoints.Curve.Record
open Module NumberField IntermediateField
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n) (u : Nat.Primes → ℕ)
local notation "F₀" => cut (ECPoints.Curve.Record.level p n)
local notation "L₀" => Kummer.linearField E p n
local notation "R₀" => Mode.field p (k+1) B u (cut (ECPoints.Curve.Record.level p n))
local notation "M₀" => Mode.field p (k+1) B u (Kummer.linearField E p n)
variable [Normal ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]
local notation "r₀" => (AlgEquiv.restrictNormalHom (M₀) (K₁ := QB) (F := ℚ))

def rootKernel : Subgroup Gal((M₀)/ℚ) := (R₀).fixingSubgroup.map (r₀)

def rootRep : (R₀).fixingSubgroup →* Sampling.Gamma.PlaneSL p :=
  (special E p n).comp (Subgroup.inclusion
    (fixingSubgroup_antitone (Mode.le_field p (k+1) B u (F₀))))

theorem rootKernel_mem (g : GQ) :
    (r₀) g ∈ rootKernel E p k n B u ↔ g ∈ (R₀).fixingSubgroup := by
  have he : (r₀).ker ≤ (R₀).fixingSubgroup := by
    rw [IntermediateField.restrictNormalHom_ker]
    exact fixingSubgroup_antitone (radical_le E p k n B u)
  rw [rootKernel,←Subgroup.mem_comap,Subgroup.comap_map_eq_self he]

theorem rootRep_one (g : (R₀).fixingSubgroup) :
    (r₀) g.val = 1 ↔ rootRep E p k n B u g = 1 := by
  have hr := ((fixing_root (F₀) (Mode.radical p (k+1) B u) g.val).mp g.property).2
  rw [←MonoidHom.mem_ker,IntermediateField.restrictNormalHom_ker,
    rootRep,MonoidHom.comp_apply,←MonoidHom.mem_ker,Kummer.special_ker,
    Subgroup.mem_subgroupOf]
  erw [fixing_root (L₀) (Mode.radical p (k+1) B u) g.val,and_iff_left hr]
  rfl

theorem rootKernel_order :
    Nat.card (rootKernel E p k n B u) ∣ p.val * (p.val^2 - 1) := by
  let φ := (r₀).subgroupMap (R₀).fixingSubgroup
  let ψ := rootRep E p k n B u
  have eq : φ.ker = ψ.ker := by
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,Subtype.ext_iff]
    exact rootRep_one E p k n B u g
  have hd : Nat.card (rootKernel E p k n B u) = Nat.card ψ.range := by
    rw [rootKernel,← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ
      ((r₀).subgroupMap_surjective (R₀).fixingSubgroup)).toEquiv,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv,eq]
  rw [hd,←Sampling.Gamma.order]
  exact Subgroup.card_subgroup_dvd_card ψ.range

theorem event_iff_power (x : Gal((M₀)/ℚ)) :
    modeEvent E p k n B hk u x ↔ x ∈ rootKernel E p k n B u ∧ x ^ p.val ≠ 1 := by
  obtain ⟨g,rfl⟩ := AlgEquiv.restrictNormalHom_surjective QB x
  rw [event_absolute,rootKernel_mem,and_comm]
  refine and_congr_right fun hg => ?_
  let a : (R₀).fixingSubgroup := ⟨g,hg⟩
  have e := rootRep_one E p k n B u (a ^ p.val)
  rw [Subgroup.coe_pow,map_pow,map_pow] at e
  exact (width_zero_iff p (rootRep E p k n B u a)).trans (not_congr e.symm)

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.rootKernel_mem
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.rootRep_one
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.rootKernel_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.event_iff_power
