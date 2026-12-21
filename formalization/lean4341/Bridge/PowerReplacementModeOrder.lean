import Bridge.PowerReplacementRadicalMode

/-!
# Exact order drop for a nontrivial frequency

On the cyclotomic subgroup, evaluate every complex frequency on the
attained radical readings. Its kernel is detected by a single field.
Taking the p-th power divides the nontrivial image order by p.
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
variable (p : Nat.Primes) (k n : ℕ) (B : PrimeSet)
    (hk : k ≤ n) (u : Nat.Primes → ℕ)
local notation "N₀" => p.val ^ (k+1)
local notation "R" => Reading p (k+1) B
local notation "U₀" => rootsOfUnity (N₀) QB
local notation "χ₀" => Mode.character p (k+1) B u n (Nat.succ_le_succ hk)


def scaleMode (e : ℕ) (u : Nat.Primes → ℕ) : Nat.Primes → ℕ := fun v => u v * e

theorem scale_value (e : ℕ) (g : GQ) :
    Mode.value p (k+1) B (scaleMode e u) g = Mode.value p (k+1) B u g ^ e := by
  simp only [Mode.value,scaleMode,← Finset.prod_pow,pow_mul]

theorem scale_character (e : ℕ) :
    Mode.character p (k+1) B (scaleMode e u) n (Nat.succ_le_succ hk) =
      (powMonoidHom e).comp χ₀ := by
  apply MonoidHom.ext
  intro g
  apply Subtype.ext
  apply Units.ext
  rw [MonoidHom.comp_apply,powMonoidHom_apply,Subgroup.coe_pow,Units.val_pow_eq_pow_val,
    Mode.character_eq,Mode.character_eq,scale_value]

def modeSize := Nat.card (χ₀).range

variable (σ : QB →ₐ[ℚ] ℂ) (ψ : Frequency (Reading p (k+1) B))
    (rep : Represents p k B σ ψ u)

include rep in
theorem character_value (g : BaseGal p n) :
    σ (((χ₀) g).val : QB) =
      ψ (Additive.ofMul (decode p (k+1) B
        (Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B g))) := by
  rw [rep _,Mode.character_eq,Mode.value]
  apply congrArg σ
  refine (Finset.prod_attach B
    (fun v => (g.val (Mode.root p (k+1) v) / Mode.root p (k+1) v) ^ u v)).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [decode_eq,Kummer.labels_apply]

include rep in
theorem character_nontrivial (odd : 3 ≤ p.val) (hne : ψ ≠ 0) :
    (χ₀).range ≠ ⊥ := by
  intro h
  apply hne
  ext x
  obtain ⟨v,hv⟩ := (decode p (k+1) B).surjective x.toMul
  obtain ⟨g,hg⟩ := Kummer.labels_onto p n (k+1) (Nat.succ_le_succ hk) B odd v
  have h1 : (χ₀) g = 1 :=
    Subgroup.mem_bot.mp (h.le (show (χ₀) g ∈ (χ₀).range from ⟨g,rfl⟩))
  have e := character_value p k n B hk u σ ψ rep g
  rw [hg,hv,h1,Subgroup.coe_one,Units.val_one,map_one,ofMul_toMul] at e
  exact e.symm

include rep in
theorem mode_order (odd : 3 ≤ p.val) (hne : ψ ≠ 0) :
    ∃ d ≤ k, modeSize p k n B hk u = p.val ^ (d+1) ∧
      modeSize p k n B hk (scaleMode p.val u) = p.val ^ d := by
  let _ := Fintype.ofFinite (U₀)
  have hn := character_nontrivial p k n B hk u σ ψ rep odd hne
  have h := (χ₀).range.card_subgroup_dvd_card
  rw [(primitive_zeta (NeZero.ne (N₀))).card_rootsOfUnity] at h
  obtain ⟨m,hm,he⟩ := (Nat.dvd_prime_pow p.property).mp h
  cases m with
  | zero => exact False.elim (hn (Subgroup.card_eq_one.mp (he.trans (pow_zero _))))
  | succ d =>
    refine ⟨d,Nat.le_of_succ_le_succ hm,he,?_⟩
    obtain ⟨a,ha⟩ := (χ₀).range.isCyclic_iff_exists_zpowers_eq_top.mp inferInstance
    have ho : orderOf a = p.val ^ (d+1) := by rw [← Nat.card_zpowers,ha,he]
    rw [modeSize,scale_character p k n B hk u p.val,MonoidHom.range_comp,← ha,
      MonoidHom.map_zpowers,Nat.card_zpowers,powMonoidHom_apply]
    exact power_order a p ho

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.scale_character
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.character_value
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.mode_order
