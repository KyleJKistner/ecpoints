import MRField.SpecialCover

/-! # A large depth rank is witnessed by one of a fixed finite list of residual tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)

def high (A : AbVar k) (p a l r : ℕ) [Fact p.Prime]
    (θ : Labels k p a) (s : Finset Marked) : Prop :=
  ∃ N : Candidates A p a l, within N θ s ∧ r < rnk N (full N) θ s

def optimal (A : AbVar k) (p a l : ℕ) [Fact p.Prime] : Prop :=
  ∀ (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ) (s : Finset Marked),
    (∀ v ∈ s, suitable A φ v) →
    ∃ N : Candidates A p a l, balanced (specialize N φ hc) s

theorem height (A : AbVar k) (p a : ℕ) [Fact p.Prime] :
    ∃ l, optimal A p a l := actual_optimum A p a

variable {r m : ℕ} (ho : optimal A p a l)
  {θ η : Labels k p a} {s : Finset Marked}
include ho

theorem high_of_surviving {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
    (hs : Covers A φ s) (he : Agrees φ θ s) (hr : r < surviving A φ hc l) :
    high A p a l r θ s := by
  obtain ⟨N,hN⟩ := ho φ hc s hs.1
  exact ⟨N,within_of_best N s θ hs.1 he hN,hr.trans_le (survivals N θ s hc hs he)⟩

theorem high_of_depth (χ : Character k)
    (h : orderOf (submark p m a χ) = p^(a+1))
    (hs : Covers A (Character.rotation h) s)
    (he : Agrees (Character.rotation h) θ s)
    (hf : Agrees (Character.rotation h)⁻¹ η s)
    (hr : 2*r < depthRank A p a m l χ) :
    high A p a l r θ s ∨ high A p a l r η s := by
  rw [depthRank,dite_eq_left h] at hr
  by_cases hb : r < surviving A (Character.rotation h) (Character.locally_constant h) l
  · exact Or.inl (high_of_surviving ho hs he hb)
  exact Or.inr (high_of_surviving ho (reverse_cover s hs) hf
    (hc := inv_lc (Character.locally_constant h)) (by dsimp only at hr; omega))

end MRField.Ambient
#print axioms MRField.Ambient.high_of_depth
