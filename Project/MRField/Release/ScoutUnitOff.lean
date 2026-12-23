import MRField.Release.ScoutUnitSum
import MRField.Release.Bridge.ProcyclicSupport

/-!
# An unramified multiplicative cocycle contributes zero

At the off-support places only the whole global cocycle must factor
through the two degree coordinates. No factorization of a summand or
of a high-precision primitive on the global group is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1620000
set_option maxRecDepth 5400
namespace MRScout.UnitLocal
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic.Relative
open MRScout.MulBar Selmer Selmer.Primitive Selmer.Bar Function Filter Topology
variable {K : IntermediateField ℚ ℂ} [NumberField K] {ℓ p : ℕ}
    [Fact ℓ.Prime] [Fact p.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "H" => localGal K ι
local notation "U" => (Qpbar ℓ)ˣ
local notation "π" => resK K ι
local notation "σ" => LocalCoh.Base.act (base K ι)
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)
local notation "G" => GK K

open ECPoints.Global.Procyclic

def unramified (z : G → G → qbarˣ) : Prop :=
  Factors₂ (localDegree K ι) (fun i j => z (π i) (π j))

theorem of_unramified {n : ℕ} [NeZero n] (z : G → G → qbarˣ)
    (lz : LC₂ (𝓝) z) (hz : MulBar.Cycle (spinK K) z) (hn : ∀ i j, z i j ^ n = 1)
    (hu : unramified ι z) : trivialAt ι z := by
  obtain ⟨x,lx,cx,hx⟩ := UnitGlobal.read z lz hz hn
  have h : Factors₂ (localDegree K ι) (fun i j => x (π i) (π j)) := by
    intro a b c e hab hce
    apply rootChar_inj n
    rw [hx,hx]
    exact hu hab hce
  let t := scalar_cycle (lc_tateLine K n) lx cx
  obtain ⟨b,lb,hb,_⟩ := Procyclic.Cycle.numberField
    (t.pull π (continuous_resK K ι)) h
  have lc : IsLocallyConstant b := (IsLocallyConstant.iff_eventually_eq _).mpr lb
  refine ⟨fun g => emb ι (rootChar n (b g)), lc.comp (fun a => emb ι (rootChar n a)), ?_⟩
  intro g h
  have e : tateLine K n (π g) * b h - b (g*h) + b g = x (π g) (π h) :=
    congrFun (congrFun hb g) h
  rw [← hx,← e,AddChar.map_add_eq_mul,AddChar.map_sub_eq_div,rootChar_spin,d,
    map_mul,map_div,move]

end MRScout.UnitLocal
#print axioms MRScout.UnitLocal.of_unramified
