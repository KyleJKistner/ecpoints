import MRField.Release.QAProbeReport
import MRField.Release.QAProbeApplication

/-! # Recording all candidate tests before a table, a direction and an order are selected -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace MRField.FinitePair
open MRChecks.Layout MRField.Arrays QAProbe QAProbe.Record
open scoped Classical
variable {p l : ℕ} [Fact p.Prime] {Γ Λ I : Type} {X : Fin l → Type}
    (W : I → Plan p l Λ) [Finite I]
    [∀ i, Module.Finite (ZMod p) (W i).V] [∀ i, Module.Finite (ZMod p) (W i).W]

abbrev AllQuestions := Σ i, Question (W i)

def encodeAll : AllQuestions W ↪ ℕ := by
  let _ := Fintype.ofFinite I
  let _ : ∀ i, Fintype (Report (W i)) := fun i => reportType (W i)
  exact (Fintype.equivFin (AllQuestions W)).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

def encodeOne (i : I) : Question (W i) ↪ ℕ :=
  { toFun := fun x => encodeAll W ⟨i,x⟩
    inj' := by
      intro x y e
      have e' : (⟨i,x⟩ : AllQuestions W) = ⟨i,y⟩ := (encodeAll W).injective e
      exact eq_of_heq (Sigma.mk.inj e').2 }

variable (ask : ∀ i, Question (W i) → Triple X → Prop)

def allTests (n : ℕ) (xs : List (Sigma X)) : Bool :=
  decide (∃ (e : AllQuestions W) (v : Triple X), encodeAll W e = n ∧ pack v = xs ∧ ask e.1 e.2 v)

theorem stores_all (m : Marking X Γ Λ) (h : m.test = allTests W ask) (i : I) :
    Stores (encodeOne W i) (ask i) m := by
  intro q w
  rw [h,allTests,decide_eq_true_eq]
  change (∃ (e : AllQuestions W) (v : Triple X), encodeAll W e = encodeAll W ⟨i,q⟩ ∧
    pack v = pack w ∧ ask e.1 e.2 v) ↔ _
  constructor
  · rintro ⟨e,v,code,eq,good⟩
    have ee := (encodeAll W).injective code
    have ev := pack_inj eq
    subst e v
    exact good
  exact fun hh => ⟨⟨i,q⟩,w,rfl,rfl,hh⟩

end MRField.FinitePair
#print axioms MRField.FinitePair.encodeOne
#print axioms MRField.FinitePair.stores_all
