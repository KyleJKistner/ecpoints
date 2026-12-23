import MRField.NearLaw

/-!
# A test on an arbitrary fiber, with signed weights
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Sites
open Finset Frobenius Real
open scoped BigOperators

variable {Ω G : Type} [Fintype Ω] [Fintype G] {q : Ω → G} {δ : ℝ}
    {P : Ω → Prop} [DecidablePred P] {B : G → Prop} [DecidablePred B]
    {read : {w // P w} → {x // B x}}

theorem Near.on_fibre (h : Near q δ)
    (hp : ∀ u, P u ↔ B (q u)) (hr : ∀ u, (read u).val = q u.val)
    [Nonempty {w // P w}]
    (f : {g // B g} → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    |(𝔼 u, f (read u)) - 𝔼 g, f g| ≤ δ := by
  let S := univ.filter B
  have hs (g : G) : g ∈ S ↔ B g := by simp [S]
  have hh (u : Ω) : q u ∈ S ↔ P u := (hs _).trans (hp u).symm
  have h₀ : S.Nonempty := by
    obtain ⟨u,hu⟩ := ‹Nonempty {w // P w}›.some
    exact ⟨_,(hh u).mpr hu⟩
  let a : G → ℝ := fun g => if h : B g then f ⟨g,h⟩ else 0
  have ha (g : G) : 0 ≤ a g ∧ a g ≤ 1 := by
    unfold a
    split
    · exact hf _
    · exact ⟨le_rfl,zero_le_one⟩
  have hq := h.conditional S h₀ a ha
  let e := Equiv.subtypeEquivRight hh
  have h₁ : (𝔼 u : {x // q x ∈ S}, a (q u.val)) = 𝔼 v, f (read v) := by
    apply Fintype.expect_equiv e
    intro u
    have hv := (hs (q u.val)).mp u.prop
    rw [show a (q u.val) = f ⟨q u.val,hv⟩ by simp only [a,dite_eq_left hv]]
    exact congrArg f (Subtype.ext (hr (e u)).symm)
  have h₂ : (𝔼 g ∈ S, a g) = 𝔼 g, f g := by
    rw [expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,Fintype.card_subtype,
      Finset.sum_subtype S hs a]
    have hval (v : {x // B x}) : a v.val = f v := by simp [a,v.prop]
    simp only [hval,S]
    infer_instance
  rwa [h₁,h₂] at hq

theorem Near.signed (h : Near q δ)
    (hp : ∀ u, P u ↔ B (q u)) (hr : ∀ u, (read u).val = q u.val)
    [Nonempty {w // P w}]
    (f : {g // B g} → ℝ) (hf : ∀ g, |f g| ≤ 1) :
    |(𝔼 u, f (read u)) - 𝔼 g, f g| ≤ 2*δ := by
  let a (g : {g // B g}) := max (f g) 0
  let b (g : {g // B g}) := max (-f g) 0
  have h₁ := h.on_fibre hp hr a (fun g =>
    ⟨le_max_right _ _,max_le (abs_le.mp (hf g)).2 zero_le_one⟩)
  have h₂ := h.on_fibre hp hr b (fun g =>
    ⟨le_max_right _ _,max_le (neg_le.mpr (abs_le.mp (hf g)).1) zero_le_one⟩)
  have he (g) : f g = a g - b g := by unfold a b; grind
  simp_rw [he,expect_sub_distrib]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂]

end Sites
end MRField
#print axioms MRField.Sites.Near.signed
