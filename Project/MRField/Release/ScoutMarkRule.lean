import MRField.Release.ScoutMarkAny
import MRField.Release.ScoutMarkUnit
import MRField.Release.ScoutMarkSplit

/-!
# Fixed nonzero factor for the unramified cochain in the marked symbol

The input is the power residue labeling of local units and the
single-prime character comparison. The scalar is computed with the same
local invariant as the one used in the absolute sum.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 5700
namespace MRScout.Mark
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Function Filter Topology
open Multiplicative
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "π" => resK K ι
local notation "R" => resCard K ι
local notation "Q" => Qpbar ℓ
local notation "V" => finPlace K ι
local notation "χ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "C" => completionConditions (K := K) (p := p) ι
variable {ψ : Hecke K} {n j : ℕ} [NeZero n]
  (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)
  (odd : 2 < p) (m : Match (galCharacter y hy) ψ) (sur : Surjective y)
attribute [local instance] ECPoints.Global.Cyclic.reciprocity

def Label (p n j : ℕ) (ψ : Hecke K) : Prop :=
  ∀ a : Kˣ, (finPlace K ι).abv a = 1 → ∃ s : ZMod n,
    ψ.component (.fin (finPlace K ι)) ((Place.fin (finPlace K ι)).algebraUnits a) =
      tateChar p s.cast ∧
    ‖ι (inclQbar K a)^j - ι (tateChar n s)‖ < 1

include m sur in
theorem signed (unr : ∀ w, w ≠ V → ψ.Unramified w)
    (a : Kˣ) (s : ZMod p)
    (hs : ψ.component (.fin V) ((Place.fin V).algebraUnits a) = tateChar p s)
    (w : cycles χ (𝓝))
    (hw : ∀ g t, w.val g t = (y (π g)).toAdd *
      (tateLine K p (π g) * (globalCycle p ι a).val t)) :
    invariant ι C odd ((C).cls w) = -s := by
  have h := injective_tateChar p ((Sign.one_mark y hy odd a m sur V unr).trans hs)
  rw [← evaluate_at ι odd, evaluate,LinearMap.comp_apply,restrict_cup,symbol_global] at h
  let coord := invariant ι C odd
  have he := Sign.flip ι (y.comp π) (local_lc ι y hy) (globalCycle p ι a) C w hw
  exact (congrArg coord he).trans ((map_neg coord _).trans (congrArg Neg.neg h))

include m sur in
theorem symbol (hn : ¬ℓ ∣ p) (hp : p ∣ n) (hj : n*j+1 = R)
    (unr : ∀ w, w ≠ V → ψ.Unramified w) (ram : ¬ψ.Unramified V)
    (mark : Label ι p n j ψ)
    (b : G → ZMod p) (lb : LC₁ (𝓝) b) (cb : s1 χ b = 0)
    (ib : ∀ g : G, g.val ∈ Arith.Local.inertia ℓ → b g = 0)
    (w : cycles χ (𝓝))
    (hw : ∀ g t, w.val g t = (y (π g)).toAdd * (tateLine K p (π g) * b t))
    {t : G} (ht : IsGeoFrob t.val R) :
    invariant ι C odd ((C).cls w) = -b t⁻¹ := by
  obtain ⟨a,ha,e⟩ := prescribe V y hy odd m sur unr ram (b t⁻¹)
  obtain ⟨s,u,h⟩ := mark a ha
  have hq : p*(j*(n/p))+1 = R := by
    rw [mul_comm j,← mul_assoc,Nat.mul_div_cancel' hp,hj]
  have h1 : ‖ι (inclQbar K a)‖ = 1 := by rwa [abv_finPlace] at ha
  have e' := lower ι hp a h1 s h
  rw [injective_tateChar p (u.symm.trans e)] at e'
  have same := realize ι hn hq a h1 b lb cb ib ht e'
  apply signed ι y hy odd m sur unr a _ e w
  intro g l
  rw [hw,← same]

end MRScout.Mark
#print axioms MRScout.Mark.signed
#print axioms MRScout.Mark.symbol

