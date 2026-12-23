import MRField.HighProduct

/-! # Retain the actual coefficient lattices together with the bound on both residual spaces -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
namespace MRField.Ambient
open SAV Isogeny Orbit Change Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a m l r : ℕ} [hp : Fact p.Prime]

def standard (k : Type) [Field k] [NumberField k] (s : Finset Marked) :=
  ∀ v ∈ s, placeMark (site k v) = v

def budget (A : AbVar k) (p a l r : ℕ) [Fact p.Prime]
    (φ : GK k →* Indices p a) (s : Finset Marked) :=
  ∃ N : Candidates A p a l, rnk N (full N) (fun _ => φ) s ≤ r

def limited (A : AbVar k) (p a m l r : ℕ) [Fact p.Prime] (χ : Character k) :=
  ∃ h : orderOf (submark p m a χ) = p^(a+1),
  ∃ s : Finset Marked, standard k s ∧ Covers A (Character.rotation h) s ∧
    budget A p a l r (Character.rotation h) s ∧ budget A p a l r (Character.rotation h)⁻¹ s

theorem limited_lengths {χ : Character k} (h : limited A p a m l r χ) :
    (obstacles A p a m χ).card ≤ l + 2*r := by
  obtain ⟨o,s,_,hs,⟨N,hn⟩,⟨N',hn'⟩⟩ := h
  apply (depth_bound A m l χ).trans
  rw [depthRank,dite_eq_left o,two_mul]
  exact Nat.add_le_add_left (Nat.add_le_add
    ((survivals N _ s (Character.locally_constant o) hs (fun _ _ _ _ => rfl)).trans hn)
    ((survivals N' _ s (inv_lc (Character.locally_constant o)) (reverse_cover s hs)
      (fun _ _ _ _ => rfl)).trans hn')) _

theorem budget_of_low (ho : optimal A p a l) {φ : GK k →* Indices p a}
    (hc : IsLocallyConstant φ) {θ : Labels k p a} {s t : Finset Marked}
    (hs : Covers A φ (s ∪ t)) (agree : Agrees φ θ s) (low : ¬ high A p a l r θ s)
    {u : ℕ} (small : t.card ≤ u) :
    budget A p a l (r + stepSize A p a * u) φ (s ∪ t) := by
  have good : ∀ v ∈ s, suitable A φ v := fun v hv => hs.1 _ (mem_union_left _ hv)
  obtain ⟨N,hN⟩ := ho φ hc s good
  have le : rnk N (full N) θ s ≤ r := le_of_not_gt fun h =>
    low ⟨N,within_of_best N s θ good agree hN,h⟩
  refine ⟨N,(extra N (full N) (fun _ => φ) s t).trans ?_⟩
  rw [same_rank N (full N) (fun _ => φ) θ s (fun v hv g hg => (agree v hv g hg).symm)]
  exact Nat.add_le_add le (Nat.mul_le_mul_left _ small)

end MRField.Ambient
#print axioms MRField.Ambient.limited_lengths
#print axioms MRField.Ambient.budget_of_low
