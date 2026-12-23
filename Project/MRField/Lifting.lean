import MRField.Level

/-!
# Lifting across a plateau of first-digit images

For a group with parameter D, compare the images D^b ker D^(b+1)
and D^L ker D^(L+1). Equality suffices for the entire lift. No
elementary-divisor decomposition or compactness hypothesis is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace LiftGap
variable {M : Type} [AddCommGroup M] (D : AddMonoid.End M)

def digits (b : ℕ) : AddSubgroup M := (level D (b+1)).map (D ^ b)

theorem mem (b : ℕ) (x : M) :
    x ∈ digits D b ↔ D x = 0 ∧ ∃ y, (D ^ b) y = x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨?_,y,rfl⟩
    change (D ^ (b+1)) y = 0 at hy
    rw [pow_succ',end_mul] at hy
    exact hy
  · rintro ⟨hx,y,rfl⟩
    exact ⟨y,by change (D ^ (b+1)) y = 0; rw [pow_succ',end_mul]; exact hx,rfl⟩

theorem decreasing : Antitone (digits D) := by
  rintro b n he x hx
  rw [mem] at hx ⊢
  obtain ⟨hz,y,hy⟩ := hx
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  exact ⟨hz,(D ^ k) y,by rw [← end_mul,← pow_add]; exact hy⟩

theorem lifts {b N k : ℕ} (h : digits D b ≤ digits D (N-1))
    (hk : k + b ≤ N) (x : M) (hx : (D ^ (k+b)) x = 0) :
    ∃ y, (D ^ N) y = 0 ∧ (D ^ (N-k)) y = (D ^ b) x := by
  induction k generalizing x with
  | zero =>
    rw [zero_add] at hx
    exact ⟨0,map_zero _,by rw [map_zero,hx]⟩
  | succ k ih =>
    have he : (D ^ (k+b)) x ∈ digits D b := by
      rw [mem]
      refine ⟨?_,(D ^ k) x,?_⟩
      · rw [← end_mul,← pow_succ',show k+b+1 = k+1+b by omega]
        exact hx
      rw [← end_mul,← pow_add,Nat.add_comm b k]
    obtain ⟨t,ht,ht'⟩ := h he
    change (D ^ (N-1)) t = (D ^ (k+b)) x at ht'
    change (D ^ (N-1+1)) t = 0 at ht
    rw [show N - 1 + 1 = N by omega] at ht
    let w := (D ^ (N-(k+1+b))) t
    have hw : (D ^ (k+b)) (x - w) = 0 := by
      unfold w
      rw [map_sub,← end_mul,← pow_add,show k+b+(N-(k+1+b)) = N-1 by omega,ht',sub_self]
    obtain ⟨y,hy,hy'⟩ := ih (by omega) (x-w) hw
    refine ⟨t + D y,?_,?_⟩
    · rw [map_add,ht,zero_add,← end_mul,← pow_succ,pow_succ',end_mul,hy,map_zero]
    rw [map_add,← end_mul _ D,← pow_succ,show N-(k+1)+1 = N-k by omega,hy',map_sub]
    have hw' : (D ^ b) w = (D ^ (N-(k+1))) t := by
      unfold w
      rw [← end_mul,← pow_add,show b+(N-(k+1+b)) = N-(k+1) by omega]
    rw [hw']; abel

theorem at_level {b N n : ℕ} (h : digits D b ≤ digits D (N-1))
    (hb : b ≤ n) (hn : n ≤ N) (x : M) (hx : (D ^ n) x = 0) :
    ∃ y, (D ^ N) y = 0 ∧ (D ^ (N-n+b)) y = (D ^ b) x := by
  have he : n-b+b = n := by omega
  obtain ⟨y,hy,hy'⟩ := lifts D h (k := n-b) (by omega) x (by rw [he]; exact hx)
  exact ⟨y,hy,by rw [show N-n+b=N-(n-b) by omega]; exact hy'⟩

end LiftGap
end MRField
#print axioms MRField.LiftGap.at_level
