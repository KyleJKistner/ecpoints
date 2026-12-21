import Bridge.ProcyclicSchemeLabels
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Sheets

/-!
# The geometric sheets above the algebraic numbers and the completions

All labels arise by transport from a single labelling in North.QB.
The formulas are stable under every map of fields, including the
local Galois actions with the given embedding of North.QB.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 270000

namespace ECPoints.Global.CyclotomicVariety
open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD
open Function
open scoped Classical
open OAI.NumberTheory.RankCircuits.XL North Reef
open scoped Fin.CommRing

variable {p : Nat.Primes} {α : Additive North.GQ →+ Fin p.val}

namespace Labels
variable (Y : Labels p α)

abbrev base := Sp.map (algebraMap ℚ Y.L)
abbrev deck := Sp.map Y.δ.toRingHom

instance finite : IsFinite Y.base :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

instance et : Etale Y.base :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

lemma deck_over : Y.deck ≫ Y.base = Y.base := by
  unfold deck base
  rw [← Sp.map_comp]
  exact congrArg Sp.map Y.δ.comp_algebraMap

variable {K H : Type} [Field K] [Field H] [CharZero K] [CharZero H]
variable (j : North.QB →+* K) (j' : North.QB →+* H)

omit [CharZero K] in
abbrev sheetOver (i : Fin p.val) := Sp.map (j.comp (Y.sheet i))

lemma over_sheet (i : Fin p.val) :
    Y.sheetOver j i ≫ Y.base = Sp.map (algebraMap ℚ K) := by
  unfold sheetOver base
  rw [← Sp.map_comp]
  exact congrArg Sp.map (j.comp (Y.sheet i)).toRatAlgHom.comp_algebraMap

omit [CharZero K] in
lemma deck_step (i : Fin p.val) : Y.sheetOver j i ≫ Y.deck = Y.sheetOver j (i+1) := by
  unfold sheetOver deck
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun x => congrArg j (Y.step i x))


lemma sheets : Res.Sheets Y.base (Sp.map (algebraMap ℚ K)) (Y.sheetOver j) where
  «over» := Y.over_sheet j
  full a b _ := by
    obtain ⟨i,hi,hu⟩ := Y.full ((Sp.pre a).comp j) (Sp.pre b)
    refine ⟨i,?_,fun l hl => hu l ?_⟩
    · apply (show Injective Sp.pre from (show LeftInverse Sp.map Sp.pre from Sp.map_pre).injective)
      rw [← Sp.map_pre a,sheetOver,← Sp.map_comp,Sp.pre_map]
      exact hi
    · rw [← Sp.map_pre a,sheetOver,← Sp.map_comp] at hl
      rw [← hl,Sp.pre_map]
      rfl

omit [CharZero K] [CharZero H] in
lemma transport (b : K →+* H) (g : North.GQ) (h : ∀ x, b (j x) = j' (g x))
    (i : Fin p.val) :
    Sp.map b ≫ Y.sheetOver j (i-α (.ofMul g)) = Y.sheetOver j' i := by
  unfold sheetOver
  rw [← Sp.map_comp]
  apply congrArg Sp.map
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply,h,Y.action,sub_add_cancel]

end Labels
end ECPoints.Global.CyclotomicVariety

#print axioms ECPoints.Global.CyclotomicVariety.Labels.sheets
#print axioms ECPoints.Global.CyclotomicVariety.Labels.transport
