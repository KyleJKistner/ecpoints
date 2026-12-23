import MRField.SelmerFacts
import MRField.KummerCriterion

/-!
# Common precision for a character and its inverse on the full trace twist

We use the union of the actual drops for the two groups. No uniform
bound for the residual dimensions is assumed here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace MRField
open SAV Orbit MRChecks.Windows
open scoped Classical

namespace Change
variable {k : Type} [Field k] [NumberField k] (A : AbVar k) {p a : ℕ} [hp : Fact p.Prime]
    (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)

def both (hc : IsLocallyConstant φ) :=
  excluded A φ hc ∪ excluded A φ⁻¹ (inv_lc hc)

theorem both_le (hc : IsLocallyConstant φ) :
    (both A φ hc).card ≤ dimension A φ hc + dimension A φ⁻¹ (inv_lc hc) :=
  (Finset.card_union_le _ _).trans
    (Nat.add_le_add (excluded_bound A φ hc) (excluded_bound A φ⁻¹ (inv_lc hc)))

def Raises (hc : IsLocallyConstant φ) (b N : ℕ) :=
  ∀ n, b ≤ n → n ≤ N → ∀ x : selmer A φ hc n,
    ∃ y : selmer A φ hc N, ∀ g,
      (D A p a k ^ (N-n+b)) (y.val.val g) = (D A p a k ^ b) (x.val.val g)

theorem shared (hc : IsLocallyConstant φ) {b N : ℕ} (h : free (both A φ hc) b N) :
    Raises A φ hc b N ∧ Raises A φ⁻¹ (inv_lc hc) b N := by
  refine ⟨fun _ => raise A φ hc ?_,fun _ => raise A φ⁻¹ (inv_lc hc) ?_⟩
  · exact fun t ht => h t (Finset.mem_union_left _ ht)
  exact fun t ht => h t (Finset.mem_union_right _ ht)

def obstacles (p a m : ℕ) [Fact p.Prime] (χ : Character k) : Finset ℕ :=
  if h : orderOf (submark p m a χ) = p^(a+1) then
    both A (Character.rotation h) (Character.locally_constant h)
  else ∅

def Precise (p a m b N : ℕ) [Fact p.Prime] (χ : Character k) :=
  ∃ h : orderOf (submark p m a χ) = p^(a+1),
    let ψ := Character.rotation h
    let ht := Character.locally_constant h
    matched A p a ψ ht ∧ Raises A ψ ht b N ∧ Raises A ψ⁻¹ (inv_lc ht) b N

theorem precise {m b N : ℕ} {χ : Character k} (good : atLayer A p a m χ)
    (h : free (obstacles A p a m χ) b N) : Precise A p a m b N χ := by
  obtain ⟨e,hg⟩ := good
  rw [obstacles,dite_eq_left e] at h
  exact ⟨e,hg,shared A _ _ h⟩

theorem obstacles_le {m : ℕ} {χ : Character k} (h : orderOf (submark p m a χ) = p^(a+1)) :
    let ψ := Character.rotation h
    let ht := Character.locally_constant h
    (obstacles A p a m χ).card ≤ dimension A ψ ht + dimension A ψ⁻¹ (inv_lc ht) := by
  rw [obstacles,dite_eq_left h]
  exact both_le A _ _

end Change
end MRField
#print axioms MRField.Change.precise
#print axioms MRField.Change.obstacles_le
