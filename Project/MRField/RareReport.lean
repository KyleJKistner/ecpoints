import MRField.RareCell

/-! # A refined report fixes exceptional options and leaves large fibres elsewhere -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Sampling.Uniform
open Finset Function
open scoped Classical BigOperators
variable {I D Ω : Type} {X : I → Type} (f : ∀ i, X i → D) (δ : ℝ)
variable (s : I → Prop)

def pinned (i : I) (x : X i) := s i ∨ scarceCell (f i) δ x

def reportCell (i : I) (x : X i) : Option (X i) × D :=
  (if pinned f δ s i x then some x else none, f i x)

local notation "π" => reportCell f δ s
variable (y : Record (reportCell f δ s)) (i : I)
local notation "F" => Cell π y

theorem report_agree (x z : F i) : f i x.val = f i z.val :=
  congrArg Prod.snd (equal_record π y i x z)

theorem pinned_iff {x z : X i} (h : f i x = f i z) :
    pinned f δ s i x ↔ pinned f δ s i z := by
  simp only [pinned,scarceCell,h]

theorem pinned_unique (x : F i) (hx : pinned f δ s i x.val) : Subsingleton (F i) := by
  have hh (z : F i) : x = z := by
    have ht := (pinned_iff f δ s i (report_agree f δ s y i x z)).mp hx
    have h := congrArg Prod.fst (equal_record π y i x z)
    simp only [reportCell,hx,ht,↓reduceIte,Option.some.injEq] at h
    exact Subtype.ext h
  exact ⟨fun z w => (hh z).symm.trans (hh w)⟩

theorem report_size [Finite (X i)] (x : F i) (hx : ¬ pinned f δ s i x.val) :
    δ * Nat.card (X i) ≤ (Nat.card (F i) : ℝ) := by
  let _ : Nonempty (X i) := ⟨x.val⟩
  have h : δ ≤ recordMass (f i) (f i x.val) := not_lt.mp (fun h => hx (Or.inr h))
  have h' := (le_div_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mp h
  let g : {z // f i z = f i x.val} → F i := fun z => ⟨z.val,by
    apply Eq.trans _ x.prop
    apply Subtype.ext
    change reportCell f δ s i z.val = reportCell f δ s i x.val
    have hn := mt (pinned_iff f δ s i z.prop).mp hx
    simp only [reportCell,hn,hx,↓reduceIte,z.prop]⟩
  exact h'.trans (Nat.cast_le.mpr (Nat.card_le_card_of_injective g
    (fun _ _ he => Subtype.ext (congrArg (fun t : F i => t.val) he))))

theorem condition_bound {Z : Type} [Fintype Z] [Nonempty Z] [Fintype Ω]
    (g : Z → Ω) (hg : Injective g) {E : Ω → Prop} {P : Z → Prop}
    (h : ∀ z, P z → E (g z)) {τ : ℝ} (ht : 0 ≤ τ)
    (hs : δ * Nat.card Ω ≤ (Nat.card Z : ℝ))
    (he : prob E ≤ δ * τ) : prob P ≤ τ := by
  have : Nonempty Ω := Nonempty.map g inferInstance
  have h₀ : (Nat.card {z // P z} : ℝ) ≤ Nat.card {x // E x} :=
    Nat.cast_le.mpr (Nat.card_le_card_of_injective
      (fun z => ⟨g z.val,h z.val z.prop⟩)
      (fun _ _ e => Subtype.ext (hg (congrArg Subtype.val e))))
  rw [uniform,← Nat.card_eq_fintype_card,div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)] at he ⊢
  exact (h₀.trans he).trans (by rw [mul_comm δ τ,mul_assoc]; exact mul_le_mul_of_nonneg_left hs ht)

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.report_size
#print axioms MRField.Sampling.Uniform.condition_bound
