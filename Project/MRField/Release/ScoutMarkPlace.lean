import MRField.Release.ScoutMarkAny
import MRField.Release.ScoutUnitClean

/-!
# One arbitrarily chosen prolongation per finite place

The normalization comparison is needed only at order p. In the
induction, p-th powers and division by global boundaries preserve
whichever embedding witnesses local vanishing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6200
namespace MRScout.AnyPlace
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative
open MRScout.UnitGlobal MRScout.UnitLocal
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization ECPoints.Global.Cyclic
open Function Filter Topology
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
local notation "G" => GK K
local notation "σ" => spinK K
local notation "χ" => tateLine K p
variable {z : GK K → GK K → qbarˣ} {ℓ q : ℕ} [Fact ℓ.Prime] [Fact q.Prime]
  {ι : qbar →+* Qpbar ℓ} {κ : qbar →+* Qpbar q}

def zeroAt (v : FinPlace K) (z : G → G → qbarˣ) : Prop :=
  ∃ (q : ℕ) (_ : Fact q.Prime) (ι : qbar →+* Qpbar q), finPlace K ι = v ∧ trivialAt ι z

theorem on_place (v : FinPlace K) (e : finPlace K ι = v) (h : trivialAt ι z) :
    zeroAt v z := ⟨ℓ,inferInstance,ι,e,h⟩

theorem power (v : FinPlace K) (h : zeroAt v z) (n : ℕ) :
    zeroAt v (fun g t => z g t ^ n) := by
  obtain ⟨_,_,u,e,d⟩ := h
  exact on_place v e (pow_at u d n)

theorem divide (v : FinPlace K) (h : zeroAt v z) (b : G → qbarˣ) (lb : IsLocallyConstant b) :
    zeroAt v (fun g t => z g t / MulBar.d σ b g t) := by
  obtain ⟨_,_,u,e,d⟩ := h
  exact on_place v e (div_at u d (UnitLocal.restrict u b lb))

theorem zero (odd : 2 < p) (x : cycles χ (𝓝)) (b : G → qbarˣ)
    (lb : IsLocallyConstant b)
    (e : ∀ g h, rootChar p (x.val g h) = z g h / MulBar.d σ b g h)
    (h : zeroAt (finPlace K ι) z) :
    restrictAt K p ι ((absoluteConditions K p).cls x) = 0 := by
  obtain ⟨_,_,j,hj,hd⟩ := h
  have hx := equality j x 0 b lb e ((compare_zero j z).mpr hd)
  rw [map_zero] at hx
  apply (invariant ι (completionConditions ι) odd).injective
  rw [map_zero]
  change evaluate ι odd _ = 0
  rw [Mark.same ι odd _ j hj.symm,evaluate,LinearMap.comp_apply,hx,map_zero]

theorem residual (odd : 2 < p) (h : LC₂ (𝓝) z) (hz : MulBar.Cycle σ z)
    (hp : ∀ g t, z g t ^ p = 1) (loc : ∀ v, zeroAt v z) : trivial z := by
  obtain ⟨w,lw,cw,hw⟩ := UnitGlobal.read z h hz hp
  let t : cycles χ (𝓝) := ⟨w,mem_cycles.mpr ⟨lw,cw⟩⟩
  have support : Supported ∅ ((absoluteConditions K p).cls t) := by
    intro l _ i _
    exact zero odd t (fun _ => 1) (IsLocallyConstant.const _)
      (fun g u => by change rootChar p (w g u) = _; rw [hw,MulBar.d,map_one,div_one,mul_one,div_one])
      (loc _)
  have eq := supported_zero odd _ support (fun v => False.elim v.property)
  obtain ⟨b,lb,hb⟩ := ((absoluteConditions K p).cls_zero t).mp eq
  change s1 χ b = w at hb
  refine ⟨fun g => rootChar p (b g), ((IsLocallyConstant.iff_eventually_eq _).mpr lb).comp _, ?_⟩
  funext i j
  rw [← hw,← hb,s1,AddChar.map_add_eq_mul,AddChar.map_sub_eq_div,rootChar_spin,MulBar.d]

theorem hasse (odd : 2 < p) (m : ℕ)
    (h : LC₂ (𝓝) z) (hz : MulBar.Cycle σ z) (kill : ∀ i j, z i j ^ (p^m) = 1)
    (loc : ∀ v, zeroAt v z) : trivial z := by
  induction m generalizing z with
  | zero =>
    refine ⟨fun _ => 1,IsLocallyConstant.const _,?_⟩
    funext i j
    simpa only [MulBar.d,map_one,div_one,mul_one,pow_zero,pow_one] using (kill i j).symm
  | succ m ih =>
    have pow : trivial (fun i j => z i j ^ p) :=
      ih (continuous_power h p) (MulBar.power hz p)
        (fun i j => by rw [← pow_mul,← pow_succ',kill])
        (fun v => power v (loc v) p)
    obtain ⟨b,lb,h1,h2,h3⟩ := peel h hz pow
    obtain ⟨c,lc,hc⟩ := residual odd h1 h2 h3 (fun v => divide v (loc v) b lb)
    refine ⟨fun g => c g * b g,lc.mul lb,?_⟩
    funext g h
    rw [MulBar.d_mul,hc,div_mul_cancel]

end MRScout.AnyPlace
#print axioms MRScout.AnyPlace.zero
#print axioms MRScout.AnyPlace.hasse

