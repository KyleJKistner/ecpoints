import MRField.Kummer
import MRField.Divide
import MRField.Mordell
import MRField.Tower

/-!
# A Kummer criterion for Question A, without residual assumptions

A tower and an opposite tower are required on the *full* trace-zero
module. Passing to a pair of mutually dual simple rational constituents
is a separate issue.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

open Orbit Filter
open scoped Topology
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (p a : ℕ) [hp : Fact p.Prime]

abbrev Action (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ) :=
  twist (LastStep p a) (pointAction A k) φ hc

abbrev PointTower (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ) :=
  Division (Action A p a φ hc) (delta p a (Geom A))

def Realized (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ) : Prop :=
  ∃ T : PointTower A p a φ hc, T.Full

theorem realized_iff {χ : Character k} (φ : GK k →* Indices p a)
    (hc : IsLocallyConstant φ) (ho : Function.Surjective φ) (hk : χ.ker ≤ φ.ker) :
    Realized A p a φ hc ↔ Rising A φ (LastStep p a) := by
  have := mw (LastStep p a) A φ hc ho hk
  exact (Division.exists_iff (ramified p a (pointAction A k) φ hc) hp.out
    (divisible A _ hp.out.pos)).symm.trans (rising_iff _ A φ hc ho).symm

omit [NumberField k] in
theorem inv_lc {C : Type} [CommGroup C] {φ : GK k →* C}
    (hf : IsLocallyConstant φ) : IsLocallyConstant (φ⁻¹) := hf.comp Inv.inv

def matched (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ) : Prop :=
  Realized A p a φ hc ∧ Realized A p a (φ⁻¹) (inv_lc hc)

theorem matched_iff {χ : Character k} (h : orderOf χ = p^(a+1)) :
    matched A p a (Character.rotation h) (Character.locally_constant h) ↔
      Rising A (Character.rotation h) (LastStep p a) := by
  let φ := Character.rotation h
  have hc := Character.locally_constant h
  have ho := Character.onto h
  have hk : χ.ker ≤ φ.ker := (Character.rotation_ker h).symm.le
  have ho' : Function.Surjective (φ⁻¹ : GK k →* Indices p a) := by
    intro i
    obtain ⟨g,hg⟩ := ho i⁻¹
    exact ⟨g,(congrArg Inv.inv hg).trans (inv_inv i)⟩
  have hk' : χ.ker ≤ (φ⁻¹).ker := by
    intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.inv_apply,MonoidHom.mem_ker.mp (hk hg),inv_one]
  exact ⟨fun ht => (realized_iff A p a φ hc ho hk).mp ht.1,
    fun ht => ⟨(realized_iff A p a φ hc ho hk).mpr ht,
      (realized_iff A p a _ (inv_lc hc) ho' hk').mpr (inverse A φ _ ht)⟩⟩

def atLayer (m : ℕ) (χ : Character k) : Prop :=
  ∃ h : orderOf (submark p m a χ) = p^(a+1),
    matched A p a (Character.rotation h) (Character.locally_constant h)

theorem atLayer_iff (m : ℕ) (χ : Character k) : atLayer A p a m χ ↔ layer A p m a χ :=
  exists_congr fun h => matched_iff A p a h

theorem kummer_criterion {m : ℕ} (hm : 0 < m) :
    QuestionA A p m ↔ ∀ i < m, Tendsto (fun X => fraction (marks k (p^m) X)
      (atLayer A p i m)) atTop (𝓝 0) := by
  have he (i) : atLayer A p i m = layer A p m i :=
    funext fun χ => propext (atLayer_iff A p i m χ)
  simp only [he]
  exact layer_criterion A hm

end MRField
#print axioms MRField.kummer_criterion
