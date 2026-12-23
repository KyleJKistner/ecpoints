import MRField.Release.ScoutConjugate

/-!
# Twisted conjugation on the actual supported character space

Pass to the quotient only after checking valuations off the support.
The character in the target is determined by its absolute evaluations.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}
local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable (fix : ∀ g, tateLine K p g = 1)
    (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s) (base_in : Detection.support K s ⊆ U)
    {σ : GQ} {e : K ≃+* K} (lift : GalLift σ e.toRingHom)
    (stable : ∀ v : FinPlace K, v.comap e.toRingHom ∈ U ↔ v ∈ U)

include hp base_in in
theorem away_u (v : FinPlace K) (hv : v ∉ U) : ¬ v.resPrime.val ∣ p :=
  Detection.away hp v (fun (m : v ∈ Detection.support K s) => hv (base_in m))

include fix hp base_in in
theorem supported (a : Kˣ) (off : ∀ v ∉ U, (valuation v a : k) = 0) :
    ∃ z : Characters p U, ∀ g : GK K, z.val (π g) = Kummer.cocycle p a g := by
  have no : ramKernel U ≤ (Kummer.character fix a).ker := by
    have closed := ((IsLocallyConstant.iff_eventually_eq _).mpr (Kummer.lc p a)).isClosed_fiber 0
    apply ramKernel_le_normal U closed
    intro v hv i hi
    change Kummer.cocycle p a i = 0
    rw [cocycle_tame (away_u hp base_in v hv) a hi,off v hv,zero_mul]
  let b := QuotientGroup.lift (ramKernel U) (Kummer.character fix a) no
  have lc : IsLocallyConstant b := by
    intro W
    rw [← (QuotientGroup.isQuotientMap_mk (ramKernel U)).isOpen_preimage]
    exact (((IsLocallyConstant.iff_eventually_eq _).mpr (Kummer.lc p a)).comp ofAdd) W
  refine ⟨⟨fun g => (b g).toAdd,lc.comp toAdd,fun g h => ?_⟩,fun _ => rfl⟩
  change (b (g*h)).toAdd = (b h).toAdd + (b g).toAdd
  rw [map_mul,add_comm]
  rfl

include fix hp base_in lift stable in
theorem existence (z : Characters p U) :
    ∃ w : Characters p U, ∀ g : GK K,
      w.val (π g) = (modCyc p σ).val * z.val (π (lift.pull g)) := by
  obtain ⟨a,h⟩ := character_kummer fix z
  have off := valuation_of_character (f := z) (a := a) (away_u hp base_in) h
  obtain ⟨w,hw⟩ := supported fix hp base_in (Units.map e.toRingHom.toMonoidHom a) (by
    intro v hv
    rw [valuation_turn]
    exact off _ (fun he => hv ((stable _).mp he)))
  exact ⟨w,fun g => by rw [hw,h,transported fix lift]⟩

theorem ext_char (y z : Characters p U)
    (h : ∀ g : GK K, y.val (π g) = z.val (π g)) : y = z := by
  apply Subtype.ext
  funext u
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel U) u
  exact h g

def twist : Module.End k (Characters p U) where
  toFun z := (existence fix hp base_in lift stable z).choose
  map_add' z w := by
    apply ext_char
    intro g
    change (existence fix hp base_in lift stable (z+w)).choose.val (π g) =
      (existence fix hp base_in lift stable z).choose.val (π g) +
      (existence fix hp base_in lift stable w).choose.val (π g)
    simp only [(existence fix hp base_in lift stable _).choose_spec]
    exact mul_add _ _ _
  map_smul' c z := by
    apply ext_char
    intro g
    change (existence fix hp base_in lift stable (c • z)).choose.val (π g) =
      c * (existence fix hp base_in lift stable z).choose.val (π g)
    simp only [(existence fix hp base_in lift stable _).choose_spec]
    exact mul_left_comm _ _ _

theorem twist_apply (z : Characters p U) (g : GK K) :
    (twist fix hp base_in lift stable z).val (π g) = (modCyc p σ).val * z.val (π (lift.pull g)) :=
  (existence fix hp base_in lift stable z).choose_spec g

end MRScout.Residual
#print axioms MRScout.Residual.away_u
#print axioms MRScout.Residual.supported
#print axioms MRScout.Residual.existence
#print axioms MRScout.Residual.ext_char
#print axioms MRScout.Residual.twist
#print axioms MRScout.Residual.twist_apply
