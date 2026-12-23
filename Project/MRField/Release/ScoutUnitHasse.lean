import MRField.Release.ScoutUnitScalar

/-!
# Multiplicative local-global injectivity and residual descent

For odd p the old absolute scalar theorem suffices at all p-power
precisions. Lift a global primitive through the pth power as a cochain.
No local lift of a one-cocycle and no restricted-support enlargement
are needed in this part of the argument.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 5700
namespace MRScout.UnitGlobal
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative
open MRScout.MulBar MRScout.UnitLocal Selmer Selmer.Primitive Selmer.Bar Function Filter Topology
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
local notation "G" => GK K
local notation "σ" => spinK K
local notation "χ" => tateLine K p

omit [NumberField K] in
theorem continuous_power {z : G → G → qbarˣ} (h : LC₂ (𝓝) z) (m : ℕ) :
    LC₂ (𝓝) (fun g t => z g t ^ m) :=
  (ECPoints.LocalCup.lc_iff _).mpr (((ECPoints.LocalCup.lc_iff _).mp h).comp (· ^ m))

omit [NumberField K] in
theorem peel {z : G → G → qbarˣ} (h : LC₂ (𝓝) z) (hz : Cycle σ z)
    (hpow : trivial (fun i j => z i j ^ p)) :
    ∃ b : G → qbarˣ, IsLocallyConstant b ∧
      LC₂ (𝓝) (fun i j => z i j / d σ b i j) ∧
      Cycle σ (fun i j => z i j / d σ b i j) ∧
      ∀ i j, (z i j / d σ b i j) ^ p = 1 := by
  obtain ⟨a,la,ha⟩ := hpow
  let b := fun g => (pow_surjective p (a g)).choose
  have eq : (fun g => b g ^ p) = a := funext fun g => (pow_surjective p (a g)).choose_spec
  have lb : IsLocallyConstant b := la.comp (fun x => (pow_surjective p x).choose)
  have hdb : LC₂ (𝓝) (d σ b) := continuous_d spinK_lc lb
  refine ⟨b,lb,(ECPoints.LocalCup.lc_iff _).mpr
    (((ECPoints.LocalCup.lc_iff _).mp h).div ((ECPoints.LocalCup.lc_iff _).mp hdb)),
    divide hz (dd _ _),?_⟩
  intro i j
  rw [div_pow,← d_pow,eq,ha]
  exact div_self' _

theorem hasse (odd : 2 < p) (m : ℕ) (z : G → G → qbarˣ)
    (h : LC₂ (𝓝) z) (hz : Cycle σ z) (kill : ∀ i j, z i j ^ (p^m) = 1)
    (loc : everywhere z) : trivial z := by
  induction m generalizing z with
  | zero =>
    refine ⟨fun _ => 1,IsLocallyConstant.const _,?_⟩
    funext i j
    simpa only [d,map_one,div_one,mul_one,pow_zero,pow_one] using (kill i j).symm
  | succ m ih =>
    have pow : trivial (fun i j => z i j ^ p) :=
      ih _ (continuous_power h p) (power hz p)
        (fun i j => by rw [← pow_mul,← pow_succ',kill])
        (fun v => pow_at _ (loc v) p)
    obtain ⟨b,lb,h1,h2,h3⟩ := peel h hz pow
    obtain ⟨c,lc,hc⟩ := residual odd _ h1 h2 h3
      (fun v => div_at _ (loc v) (UnitLocal.restrict _ b lb))
    refine ⟨fun g => c g * b g,lc.mul lb,?_⟩
    funext g h
    rw [d_mul,hc,div_mul_cancel]

theorem collapse (odd : 2 < p) (m : ℕ) (z : G → G → qbarˣ)
    (h : LC₂ (𝓝) z) (hz : Cycle σ z) (kill : ∀ i j, z i j ^ (p^m) = 1)
    (loc : everywhere (fun i j => z i j ^ p)) :
    ∃ (w : G → G → ZMod p) (b : G → qbarˣ), LC₂ (𝓝) w ∧ s2 χ w = 0 ∧
      IsLocallyConstant b ∧ ∀ i j, rootChar p (w i j) = z i j / d σ b i j := by
  have hp := hasse odd m _ (continuous_power h p) (power hz p)
    (fun i j => by rw [pow_right_comm,kill,one_pow]) loc
  obtain ⟨b,lb,h1,h2,h3⟩ := peel h hz hp
  obtain ⟨w,lw,cw,hw⟩ := read _ h1 h2 h3
  exact ⟨w,b,lw,cw,lb,hw⟩

end MRScout.UnitGlobal
#print axioms MRScout.UnitGlobal.hasse
#print axioms MRScout.UnitGlobal.collapse
