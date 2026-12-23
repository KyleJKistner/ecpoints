import MRField.Release.QAInterpPanelData
import MRField.Release.QACornerLayout

/-! Exact character comparison on the whole cube from individual
proper edges at a fixed local element. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6800
namespace QAInterp
open MRField Orbit SAV Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}
  [hp : Fact p.Prime] (F : Grid k p m t l M) (u v : Fin l → Fin M) (side : Bool)
  {j : Fin l} {J : Finset (Fin l)}
local notation "σ" => actSign p t side
local notation "D" => insert j J
local notation "η" => atVertex F u v side
local notation "sw" => switch F u v σ

omit hp in
theorem switch_neutral (B : Finset (Fin l)) (i : Fin l) (hi : i ∉ B)
    (g : GK k) (eq : η (insert i B) g = η B g) : sw i g = 1 := by
  have h : rot F u v σ (insert i B) g = rot F u v σ B g := congrArg Inv.inv eq
  rw [edge _ _ _ _ _ _ hi] at h
  exact mul_right_cancel (h.trans (one_mul _).symm)

omit hp in
theorem vertex_prod (g : GK k) (H : Finset (Fin l)) :
    (η H g)⁻¹ = (∏ i ∈ H, sw i g) * (η ∅ g)⁻¹ := by
  change rot F u v σ H g = _ * rot F u v σ ∅ g
  induction H using Finset.induction_on with
  | empty => rw [prod_empty,one_mul]
  | @insert i H hi ih => rw [edge _ _ _ _ _ _ hi,ih,prod_insert hi,mul_assoc]

omit hp in
theorem vertex_same (g : GK k) (H B : Finset (Fin l))
    (he : ∀ i ∈ H, i ∉ B → sw i g = 1) (hb : ∀ i ∈ B, i ∉ H → sw i g = 1) :
    η H g = η B g := by
  apply inv_injective
  rw [vertex_prod F u v side g H,vertex_prod F u v side g B]
  have h : (∏ i ∈ H ∩ B, sw i g) = ∏ i ∈ H, sw i g :=
    prod_subset inter_subset_left (fun i hi hn => he i hi (fun a => hn (mem_inter.mpr ⟨hi,a⟩)))
  have b : (∏ i ∈ H ∩ B, sw i g) = ∏ i ∈ B, sw i g :=
    prod_subset inter_subset_right (fun i hi hn => hb i hi (fun a => hn (mem_inter.mpr ⟨a,hi⟩)))
  rw [← h,← b]

variable (x : QACorner.Point)
local notation "τ" => QACorner.Point.map k x

omit hp in
theorem constant_of_switch (h : ∀ i ∈ D, ∀ g, sw i (τ g) = 1) :
    QACorner.ConstantAt j J η x := by
  intro I hi g
  have le := (Finset.ssubset_iff_subset_ne.mp hi).1
  exact vertex_same F u v side _ I D (fun i e _ => h i (le e) g) (fun i e _ => h i e g)

omit hp in
theorem varies_of_switch (a : Fin l) (h : ∀ i ∈ D, i ≠ a → ∀ g, sw i (τ g) = 1) :
    QACorner.VariesAt j J η x a := by
  constructor
  · intro I hi out g
    have le := (Finset.ssubset_iff_subset_ne.mp hi).1
    exact vertex_same F u v side _ I ∅
      (fun i e _ => h i (le e) (fun eq => out (eq ▸ e)) g)
      (fun i e => (notMem_empty i e).elim)
  intro I hi mem g
  have le := (Finset.ssubset_iff_subset_ne.mp hi).1
  exact vertex_same F u v side _ I D (fun i e off => (off (le e)).elim)
    (fun i hi off => h i hi (fun eq => off (eq.symm ▸ mem)) g)

end QAInterp
#print axioms QAInterp.switch_neutral
#print axioms QAInterp.vertex_prod
#print axioms QAInterp.vertex_same
#print axioms QAInterp.constant_of_switch
#print axioms QAInterp.varies_of_switch
