import MRField.Release.QAInterpConsistency

/-! Finite-level readings of the actual shifted Kummer representatives.
Recovering a normalized coefficient of order r costs at most r further
digits. Only evaluations on its own closed face enter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QAProbe
open MRField MRField.Orbit QAInterp
open MRChecks.Power MRChecks.Interpolation
open Filter Finset
open scoped Classical

section Coefficients
variable {ι M X : Type} [AddCommGroup M] [TopologicalSpace X]
    {p t : ℕ} [Fact p.Prime]

/-- Congruence at the vertices, before division, controls a coefficient
at any prescribed finite level after division. -/
theorem coefficient_eq (x y : Finset ι → Tate p t M) (H : Finset ι) (n : ℕ)
    (e : ∀ S ⊆ H, (eval (Coeff.pi p t) x S).val (#H+n) =
      (eval (Coeff.pi p t) y S).val (#H+n)) : (x H).val n = (y H).val n := by
  let π := Coeff.pi p t
  let L := multiples π (#H+n) (Tate p t M)
  have mem (S) (hs : S ⊆ H) : eval π (x-y) S ∈ L := by
    have eq : eval π (x-y) S = eval π x S - eval π y S := by
      simp only [eval,Pi.sub_apply,smul_sub,sum_sub_distrib]
    rw [eq]
    exact (value_zero _ _).mp (sub_eq_zero.mpr (e S hs))
  have low := MRChecks.Interpolation.proper π L (x-y) H
    (fun _ hs => mem _ (Finset.ssubset_iff_subset_ne.mp hs).1)
  have h : π^#H • (x H - y H) ∈ L := by
    simpa only [sub_sub_cancel,Pi.sub_apply] using L.sub_mem (mem H (Finset.Subset.refl _)) low
  obtain ⟨z,hz⟩ := h
  apply sub_eq_zero.mp
  apply (value_zero (x H - y H) n).mpr
  refine ⟨z,regular_tate p t M #H ?_⟩
  exact hz.trans (by rw [pow_add π,mul_smul])

theorem coefficient_lc (x : X → Finset ι → Tate p t M) (H : Finset ι) (n : ℕ)
    (e : ∀ S ⊆ H, IsLocallyConstant fun g => (eval (Coeff.pi p t) (x g) S).val (#H+n)) :
    IsLocallyConstant (fun g => (x g H).val n) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [eventually_all.mpr (fun S : ↥H.powerset =>
    (e S.val (mem_powerset.mp S.prop)).eventually_eq g)] with h hh
  exact coefficient_eq _ _ H n fun S hs => hh ⟨S,mem_powerset.mpr hs⟩

theorem coefficient_zero (x : Finset ι → Tate p t M) (H : Finset ι)
    (e : ∀ S ⊆ H, eval (Coeff.pi p t) x S = 0) : x H = 0 :=
  coeff_zero (Coeff.pi p t) (fun n _ h => regular_tate p t M n
    (h.trans (smul_zero _).symm)) x H e

end Coefficients

variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    {p t m l M : ℕ} [Fact p.Prime]

omit [NumberField k] in
theorem action_level (c : Trace A p t) (n : ℕ) :
    IsLocallyConstant (fun g => (actionOn A p t g c).val n) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [eventually_all.mpr (fun i : Indices p t =>
    ((pointAction A k).lc ((c.val n).val i)).eventually_eq g)] with h hh
  exact Subtype.ext (funext hh)

omit [NumberField k] in
theorem kummer_level (χ : Character k) (side : Bool) (n : ℕ) :
    IsLocallyConstant (fun g => (QAInterp.point A p t m side χ g).val n) := by
  unfold QAInterp.point
  split
  · rename_i h
    exact ((witness A side χ h).choose.crossed n).1
  exact IsLocallyConstant.const _

omit [NumberField k] in
theorem kummer_zero (χ : Character k) (side : Bool) (g : SAV.GK k)
    (hg : QAInterp.Quiet A p g) (he : χ g = 1) : QAInterp.point A p t m side χ g = 0 := by
  unfold QAInterp.point
  split
  · rename_i h
    exact inertia A _ g hg (signed_one side h.choose g he)
  rfl

variable (G : Grid k p m t l M) (u v : Fin l → Fin M) (side : Bool) (c : Trace A p t)

/-- The representative that appears in the proper equalities of panel_corner. -/
abbrev shiftedPoint :=
  shifted G u v (actSign p t side) (actionOn A p t) (values A G u v side) c

theorem shifted_level (S : Finset (Fin l)) (n : ℕ) :
    IsLocallyConstant (fun g => (shiftedPoint A G u v side c S g).val n) := by
  have hw : IsLocallyConstant (weight G u v (actSign p t side) S) :=
    (signed_lc side _ (G.order (vertex u v S))).comp (fun a => scalar p t a⁻¹)
  have hp := kummer_level A (p := p) (t := t) (m := m) (G.χ (vertex u v S)) side n
  have hb := hw.comp₂ (action_level A c n) (· • ·)
  exact (hp.comp (fun z => Coeff.pi p t • z)).comp₂ hb (fun y z => y - z + c.val n)

theorem shifted_vanish (S : Finset (Fin l)) (g : SAV.GK k) (hg : QAInterp.Quiet A p g)
    (he : G.χ (vertex u v S) g = 1) : shiftedPoint A G u v side c S g = 0 :=
  shifted_zero A G u v side _ c S g hg (signed_one side _ _ he)
    (kummer_zero A _ side g hg he)

variable (raw : SAV.GK k → Finset (Fin l) → Trace A p t)
  (H : Finset (Fin l))
  (proper : ∀ g, ∀ S ⊆ H, eval (Coeff.pi p t) (raw g) S = shiftedPoint A G u v side c S g)
include proper

theorem proper_level (n : ℕ) :
    IsLocallyConstant (fun g => (raw g H).val n) := by
  apply coefficient_lc
  intro S hs
  simp only [proper _ _ hs]
  exact shifted_level A G u v side c _ _

theorem proper_zero (g : SAV.GK k) (hg : QAInterp.Quiet A p g)
    (he : ∀ S ⊆ H, G.χ (vertex u v S) g = 1) : raw g H = 0 :=
  coefficient_zero _ _ fun S hs =>
    (proper _ _ hs).trans (shifted_vanish A G u v side c S g hg (he S hs))

end QAProbe
#print axioms QAProbe.coefficient_eq
#print axioms QAProbe.coefficient_lc
#print axioms QAProbe.coefficient_zero
#print axioms QAProbe.action_level
#print axioms QAProbe.kummer_level
#print axioms QAProbe.kummer_zero
#print axioms QAProbe.shifted_level
#print axioms QAProbe.shifted_vanish
#print axioms QAProbe.proper_level
#print axioms QAProbe.proper_zero
