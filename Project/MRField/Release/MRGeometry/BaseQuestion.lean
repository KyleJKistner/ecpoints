import MRField.Release.MRGeometry.BaseCost
import MRField.Question

/-! # Reduction to a complex subfield without any loss at finite conductor

The character correspondence preserves the weight of each field because
the host marking theorem counts its faithful characters with equal multiplicity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace MRGeometry.Base
open MRField Filter
open scoped Classical Topology
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
local notation "K" => Arch.number k

theorem count {α β : Type} [Mul α] [Mul β] (e : α ≃* β) (S : Set α) (T : Set β)
    (h : ∀ x, x ∈ S ↔ e x ∈ T) : S.ncard = T.ncard := by
  refine Set.BijOn.ncard_eq (f := e) ⟨fun x hx => (h x).mp hx,e.injective.injOn,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨x,(h x).mpr hy,rfl⟩

theorem proportions (d X : ℕ) (P : Character k → Prop) (Q : Character K → Prop)
    (h : ∀ χ, P χ ↔ Q (read k χ)) :
    fraction (marks k d X) P = fraction (marks K d X) Q := by
  have hn := count (read k) {χ ∈ marks k d X | P χ} {ψ ∈ marks K d X | Q ψ}
    (fun χ => and_congr (mem χ d X).symm (h χ))
  have hd := count (read k) (marks k d X) (marks K d X) (fun χ => (mem χ d X).symm)
  rw [fraction,fraction,hn,hd]

theorem shares {d : ℕ} (hd : d ≠ 0) (X : ℕ) (P : Ext k → Prop) (Q : Ext K → Prop)
    (h : ∀ χ : Character k, P χ.cut ↔ Q (read k χ).cut) :
    fraction (fields k d X) P = fraction (fields K d X) Q := by
  rw [← marking P X hd,← marking Q X hd]
  exact proportions d X _ _ h

theorem stable_share {d : ℕ} (hd : d ≠ 0) (X : ℕ) :
    fraction (fields k d X) (Stable A) = fraction (fields K d X) (Stable (view A)) :=
  shares hd X _ _ fun χ => (transfer A χ).2.1

theorem growth_share {d : ℕ} (hd : d ≠ 0) (X : ℕ) :
    fraction (fields k d X) (Growth A) = fraction (fields K d X) (Growth (view A)) :=
  shares hd X _ _ fun χ => (transfer A χ).2.2

theorem question {p : ℕ} (hp : p ≠ 0) (m : ℕ) :
    QuestionA A p m ↔ QuestionA (view A) p m := by
  have h : (fun X => fraction (fields k (p^m) X) (Stable A)) =
      fun X => fraction (fields K (p^m) X) (Stable (view A)) :=
    funext (stable_share A (pow_ne_zero m hp))
  unfold QuestionA
  rw [h]

theorem all_fields {p m : ℕ} (hp : p ≠ 0)
    (proved : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (B : SAV.AbVar L),
      QuestionA B p m) : QuestionA A p m :=
  (question A hp m).mpr (proved K (view A))

end MRGeometry.Base
#print axioms MRGeometry.Base.proportions
#print axioms MRGeometry.Base.stable_share
#print axioms MRGeometry.Base.growth_share
#print axioms MRGeometry.Base.question
#print axioms MRGeometry.Base.all_fields
