import MRField.Release.ScoutMatch

/-!
# Choose a global unit at a single place with any prescribed reading

Only density of K in one completion and the existing global comparison
are used. There is no simultaneous approximation or assumption on the
valuation or Artin symbol of the lift at other places.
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

variable {ψ : Hecke K} (v : FinPlace K)

theorem pick (ram : ¬ψ.Unramified v) : ∃ a : Kˣ, v.abv a = 1 ∧
    ψ.component (.fin v) ((Place.fin v).algebraUnits a) ≠ 1 := by
  rw [Hecke.unramified_iff] at ram
  push Not at ram
  obtain ⟨u,hu,ne⟩ := ram
  let S := {z : (Place.fin v).Completionˣ | v.ord z = 0 ∧ ψ.component (.fin v) z ≠ 1}
  have o : IsOpen S :=
    ((isOpen_discrete ({0} : Set ℤ)).preimage v.continuous_ord).inter
      (isOpen_ne_fun (ψ.component (.fin v)).continuous continuous_const)
  obtain ⟨a,e,f⟩ := (Place.fin v).denseRange_algebraUnits.exists_mem_open o ⟨u,hu,ne⟩
  have h := (v.ord_eq_zero_iff _).mp e
  rw [Place.coe_algebraUnits,Place.norm_algebraMap,Place.abv_fin] at h
  exact ⟨a,h,f⟩

variable (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)
    (odd : 2 < p) (m : Match (galCharacter y hy) ψ) (sur : Surjective y)
    (unr : ∀ w, w ≠ v → ψ.Unramified w)
attribute [local instance] ECPoints.Global.Cyclic.reciprocity

include odd m sur unr in
theorem prescribe (ram : ¬ψ.Unramified v) (s : ZMod p) :
    ∃ a : Kˣ, v.abv a = 1 ∧
      ψ.component (.fin v) ((Place.fin v).algebraUnits a) = tateChar p s := by
  obtain ⟨a,ha,hne⟩ := pick v ram
  let r := evaluate (pointAt v) odd ((absoluteConditions K p).cls (Cyclic.cup y hy a))
  have h : tateChar p r = ψ.component (.fin v) ((Place.fin v).algebraUnits a) :=
    Sign.one_mark y hy odd a m sur v unr
  have nr : r ≠ 0 := fun e => hne (h.symm.trans (by rw [e,AddChar.map_zero_eq_one]))
  let n := (s/r).val
  have he : n • r = s := by
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ nr]
  exact ⟨a^n, by rw [Units.val_pow_eq_pow_val,map_pow,ha,one_pow],
    by rw [map_pow,map_pow,← h,← AddChar.map_nsmul_eq_pow,he]⟩

end MRScout.Mark
#print axioms MRScout.Mark.pick
#print axioms MRScout.Mark.prescribe

