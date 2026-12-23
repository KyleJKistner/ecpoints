import MRField.HighCount
import MRField.TwistWindows

/-!
# A sufficient residual test for both actual trace twists

Only first digits admitting a fixed amount of lifting are counted.
The loss interval is charged once for the union of the two sets of
lengths. Different comparisons may be used on the two sides.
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


open LiftGap
variable {l r : ℕ}

def surviving (hc : IsLocallyConstant φ) (l : ℕ) :=
  Nat.log p (Nat.card (digits (parameter A φ hc) l))

theorem surviving_size (hc : IsLocallyConstant φ) (l : ℕ) :
    Nat.card (digits (parameter A φ hc) l) = p ^ surviving A φ hc l := by
  have := finite_ker A φ hc
  have h := (AddSubgroup.card_dvd_of_le (in_ker (parameter A φ hc) l)).trans
    (dvd_of_eq (size A φ hc))
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp.out).mp h
  rw [surviving,hi,Nat.log_pow hp.out.one_lt]

theorem survive_compare (hc : IsLocallyConstant φ) {M : Type} [AddCommGroup M]
    {D : AddMonoid.End M} (c : Compare D (parameter A φ hc) l) (hs : Nat.card D.ker ∣ p^r) :
    surviving A φ hc l ≤ r := by
  have := finite_ker A φ hc
  have h := (high_dvd c).trans hs
  rw [surviving_size] at h
  exact Nat.le_of_dvd (pow_pos hp.out.pos r) h |> (Nat.pow_le_pow_iff_right hp.out.one_lt).mp

theorem surviving_mono (hc : IsLocallyConstant φ) : Antitone (surviving A φ hc) := by
  have := finite_ker A φ hc
  intro i j hij
  have e := AddSubgroup.card_le_of_le (decreasing (parameter A φ hc) hij)
  rw [surviving_size,surviving_size] at e
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp e

theorem long_drops (hc : IsLocallyConstant φ) (l : ℕ) :
    (after (excluded A φ hc) l).card ≤ surviving A φ hc l := by
  have := finite_ker A φ hc
  exact long_bound hp.out (dvd_of_eq (surviving_size A φ hc l))

theorem both_after (hc : IsLocallyConstant φ) (l : ℕ) :
    (both A φ hc).card ≤ l + (surviving A φ hc l + surviving A φ⁻¹ (inv_lc hc) l) := by
  have nz : 0 ∉ both A φ hc := by
    have := finite_ker A φ hc
    have := finite_ker A φ⁻¹ (inv_lc hc)
    exact fun h => (Finset.mem_union.mp h).elim (no_zero _) (no_zero _)
  apply (before_after _ l nz).trans
  refine Nat.add_le_add le_rfl ?_
  rw [both,after,Finset.filter_union]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add (long_drops A φ hc _) (long_drops A φ⁻¹ (inv_lc hc) _))

def depthRank (p a m l : ℕ) [Fact p.Prime] (χ : Character k) :=
  if h : orderOf (submark p m a χ) = p^(a+1) then
    let ψ := Character.rotation h
    let ht := Character.locally_constant h
    surviving A ψ ht l + surviving A ψ⁻¹ (inv_lc ht) l
  else 0

theorem depth_bound (m l : ℕ) (χ : Character k) :
    (obstacles A p a m χ).card ≤ l + depthRank A p a m l χ := by
  unfold obstacles depthRank
  split
  · exact both_after _ _ _ _
  simp

end Change
end MRField
#print axioms MRField.Change.survive_compare
#print axioms MRField.Change.depth_bound
