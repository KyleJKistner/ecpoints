import MRField.RankRestriction
import MRField.LocalFailure

/-! # Dropping the reserved place and every place in the fixed exceptional set -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l) {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
open Finset
variable (θ : Labels k p a) (s t : Finset Marked)
    (hs : Covers A φ (s ∪ t)) (he : Agrees φ θ s)
include hs he

theorem short_rank (hc : IsLocallyConstant φ) :
    surviving A φ hc l ≤ rnk N (full N) θ s + stepSize A p a * t.card := by
  let η : Labels k p a := fun v => if v ∈ s then θ v else φ
  have hx : same s η θ := by
    intro v hv g _
    simp only [η,ite_eq_left hv]
  have ha : Agrees φ η (s ∪ t) := by
    intro v _ g hg
    unfold η
    split
    · exact he _ ‹v ∈ s› g hg
    rfl
  have h := (survivals N η (s ∪ t) hc hs ha).trans (extra N (full N) η s t)
  rwa [same_rank N (full N) η θ s hx] at h

theorem short_high {r : ℕ} (ho : optimal A p a l)
    (hr : r + stepSize A p a * t.card < surviving A φ hc l) :
    high A p a l r θ s := by
  have h : ∀ v ∈ s, suitable A φ v := fun v hv => hs.1 _ (mem_union_left _ hv)
  obtain ⟨N,hN⟩ := ho φ hc s h
  exact ⟨N,within_of_best N s θ h he hN,
    Nat.lt_of_add_lt_add_right (hr.trans_le (short_rank N θ s t hs he hc))⟩

omit hs he in
theorem retained_high {r m d : ℕ} (ho : optimal A p a l)
    (χ : Character k) (h : orderOf (submark p m a χ) = p^(a+1))
    (η : Labels k p a)
    (cover : Covers A (Character.rotation h) (s ∪ t))
    (agree : Agrees (Character.rotation h) θ s)
    (reverse : Agrees (Character.rotation h)⁻¹ η s)
    (small : t.card ≤ d)
    (large : 2*(r + stepSize A p a * d) < depthRank A p a m l χ) :
    high A p a l r θ s ∨ high A p a l r η s := by
  rw [depthRank,dite_eq_left h] at large
  dsimp only at large
  have hc := Character.locally_constant h
  have ht := Nat.mul_le_mul_left (stepSize A p a) small
  by_cases hb : r + stepSize A p a * t.card < surviving A (Character.rotation h) hc l
  · exact Or.inl (short_high θ s t cover agree ho hb)
  exact Or.inr (short_high η s t (reverse_cover _ cover) reverse ho
    (hc := inv_lc hc) (by omega))

end MRField.Ambient
#print axioms MRField.Ambient.retained_high
