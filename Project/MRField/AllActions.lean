import MRField.KeyComparison
import MRField.FiniteIndex

/-!
# A single original coefficient level controls all changed lattices

No irreducibility, semisimplicity or bound on the heights of the
kernels is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace MRField.Isogeny
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M}
  (hd : ρ.stable D) (n b : ℕ)

def sameThrough (ρ : DiscreteAction G M) (D : AddMonoid.End M) (b n : ℕ) (g h : G) :=
  ∀ l ≤ n, ∀ (N : Kernel ρ D l), ∀ y ∈ level N.parameter b, N.action.act g y = N.action.act h y

theorem same_equiv (ρ : DiscreteAction G M) (D : AddMonoid.End M) :
    Equivalence (sameThrough ρ D b n) where
  refl _ := fun _ _ _ _ _ => rfl
  symm h := fun l hl N y hy => (h l hl N y hy).symm
  trans h k := fun l hl N y hy => (h l hl N y hy).trans (k l hl N y hy)

theorem same_index [Finite D.ker] (hd : ρ.stable D) (s : Finset G)
    (hs : separate (sameThrough ρ D b) n s) :
    s.card ≤ Nat.card (level D b) ^ Nat.card (level D b) := by
  have := keys_finite (n+b) b ρ D
  apply le_trans _ (key_bound (n+b) b ρ D)
  apply separate.le _ hs (key (n+b) b hd)
  intro g h e l hl N y hy
  exact key_agree (n+b) b hd e N (Nat.add_le_add_right hl b) hy

theorem control [Finite D.ker] (hd : ρ.stable D) :
    ∃ d, ∀ g h, (level.action d hd).act g = (level.action d hd).act h →
      ∀ l (N : Kernel ρ D l), ∀ y ∈ level N.parameter b, N.action.act g y = N.action.act h y := by
  obtain ⟨m,hm⟩ := finite_index (sameThrough ρ D b) (fun i => same_equiv i b ρ D)
    (fun _ _ h _ _ e l hl => e l (hl.trans h))
    _ (fun i => same_index i b hd)
  refine ⟨m+b,?_⟩
  intro g h e l N
  have r : sameThrough ρ D b m g h := by
    intro i hi K y hy
    exact key_agree (m+b) b hd (level_agree _ _ hd e) K (Nat.add_le_add_right hi b) hy
  exact hm g h r l l le_rfl N

end MRField.Isogeny
#print axioms MRField.Isogeny.control
