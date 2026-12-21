import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Local calculation with δ = 1 - u. Modulo π^s the untwisted Frobenius
at a good ramified place is assumed to be the nonidentity unipotent
Jordan block at width one, or the identity at width two.
The hypotheses on the depth of δ come from cyclotomic arithmetic.
-/
set_option autoImplicit false
namespace Selmer.Inertia
variable {R : Type*} [CommRing R]

/-- The lifted congruences for the kernel of the width-one matrix. -/
def one (π δ : R) (s : ℕ) (x y : R) :=
  π^s ∣ δ*x+y ∧ π^s ∣ δ*y

def two (π δ : R) (s : ℕ) (x y : R) :=
  π^s ∣ δ*x ∧ π^s ∣ δ*y

def primitive (π x y : R) := ¬(π ∣ x ∧ π ∣ y)

theorem graph (π δ : R) (s : ℕ) (x y : R) :
    one π δ s x y ↔ π^s ∣ δ*x + y ∧ π^s ∣ δ^2*x := by
  unfold one
  apply and_congr_right
  intro h
  have hd := dvd_mul_of_dvd_right h δ
  have eq : δ*(δ*x + y) = δ^2*x + δ*y := by ring
  rw [eq] at hd
  exact ⟨fun hy => (dvd_add_left hy).mp hd, fun hx => (dvd_add_right hx).mp hd⟩

variable [IsDomain R] {π δ u : R} {s v : ℕ}

theorem scalar_kernel (nz : π ≠ 0) (val : δ = π^v * u) (unit : IsUnit u) (x : R) :
    π^s ∣ δ*x ↔ π^(s-v) ∣ x := by
  rw [val, mul_comm (π^v) u, mul_assoc, unit.dvd_mul_left]
  by_cases h : v ≤ s
  · conv_lhs => lhs; rw [← Nat.add_sub_of_le h, pow_add]
    exact mul_dvd_mul_iff_left (pow_ne_zero v nz)
  · rw [Nat.sub_eq_zero_of_le (by omega : s ≤ v), pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow π (by omega)) x) (one_dvd x)

theorem width_one (nz : π ≠ 0) (val : δ = π^v * u) (unit : IsUnit u) (s : ℕ) (x y : R) :
    one π δ s x y ↔ π^s ∣ δ*x+y ∧ π^(s-2*v) ∣ x := by
  have hd : δ^2 = π^(2*v) * u^2 := by rw [val, mul_pow, mul_comm 2 v, pow_mul]
  rw [graph, scalar_kernel nz hd (unit.pow 2)]

theorem width_two (nz : π ≠ 0) (val : δ = π^v * u) (unit : IsUnit u) (s : ℕ) (x y : R) :
    two π δ s x y ↔ π^(s-v) ∣ x ∧ π^(s-v) ∣ y := by
  rw [two, scalar_kernel nz val unit, scalar_kernel nz val unit]

theorem odd_gap (p a k l : ℕ) (hp : 3 ≤ p) (hkl : k < l) (hla : l ≤ a) :
    2 * p^(a-l) < p^(a-k) := by
  have pos : 0 < p^(a-l) := Nat.pow_pos (by omega)
  calc
    _ < p * p^(a-l) := Nat.mul_lt_mul_of_pos_right (by omega) pos
    _ = p^(a-l+1) := by rw [Nat.pow_succ, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- In the short case even the doubled valuation is too small.
In the long case the depth is already at least the modulus.
This disjunction also accommodates δ = 0. -/
def separated (π δ : R) (s : ℕ) :=
  π^s ∣ δ ∨ ∃ (v : ℕ) (u : R), δ = π^v * u ∧ IsUnit u ∧ 2*v < s

theorem effective (nz : π ≠ 0) (nu : ¬IsUnit π) (sep : separated π δ s) :
    ((∃ x y, one π δ s x y ∧ primitive π x y) ↔ π^s ∣ δ) ∧
    ((∃ x y, two π δ s x y ∧ primitive π x y) ↔ π^s ∣ δ) := by
  have prim : primitive π 1 0 := fun h => nu (isUnit_of_dvd_one h.1)
  have yes (h : π^s ∣ δ) : one π δ s 1 0 ∧ two π δ s 1 0 := by
    simp [one, two, h]
  have miss (h : ¬π^s ∣ δ) : ∀ x y, one π δ s x y ∨ two π δ s x y →
      π ∣ x ∧ π ∣ y := by
    obtain ⟨v,u,hv,hu,hs⟩ := sep.resolve_left h
    intro x y hxy
    rcases hxy with h1|h2
    · obtain ⟨h1,h2⟩ := (width_one nz hv hu s x y).mp h1
      have hx := dvd_trans (dvd_pow_self π (by omega)) h2
      exact ⟨hx, (dvd_add_right (dvd_mul_of_dvd_right hx δ)).mp
        (dvd_trans (dvd_pow_self π (by omega)) h1)⟩
    · obtain ⟨hx,hy⟩ := (width_two nz hv hu s x y).mp h2
      exact ⟨dvd_trans (dvd_pow_self π (by omega)) hx,
        dvd_trans (dvd_pow_self π (by omega)) hy⟩
  constructor
  · constructor
    · rintro ⟨x,y,h,hp⟩
      by_contra no
      exact hp (miss no x y (Or.inl h))
    · intro h
      exact ⟨1,0,(yes h).1,prim⟩
  · constructor
    · rintro ⟨x,y,h,hp⟩
      by_contra no
      exact hp (miss no x y (Or.inr h))
    · intro h
      exact ⟨1,0,(yes h).2,prim⟩

omit [IsDomain R] in
/-- The inertia evaluation of an invariant generator of length t has
coordinates u * π^(s-t) * (x,y). It survives reduction precisely at t=s. -/
theorem evaluation {t : ℕ} (ht : t ≤ s) (hu : IsUnit u)
    {x y : R} (hp : primitive π x y) :
    primitive π (u * π^(s-t) * x) (u * π^(s-t) * y) ↔ t = s := by
  constructor
  · intro survives
    by_contra ne
    have hd : π ∣ π^(s-t) := dvd_pow_self π (by omega)
    have h := dvd_mul_of_dvd_right hd u
    exact survives ⟨dvd_mul_of_dvd_left h x, dvd_mul_of_dvd_left h y⟩
  · rintro rfl
    simpa only [primitive, Nat.sub_self, pow_zero, mul_one, hu.dvd_mul_left] using hp

/-- At the dyadic boundary s = 2v, the criterion really can fail.
Here δ = π = 2 and the congruences are modulo 4. -/
theorem dyadic :
    one (2:ℤ) 2 2 1 (-2) ∧ primitive (2:ℤ) 1 (-2) ∧ ¬ (2:ℤ)^2 ∣ 2 := by
  norm_num [one, primitive]

end Selmer.Inertia
#print axioms Selmer.Inertia.effective
#print axioms Selmer.Inertia.odd_gap
#print axioms Selmer.Inertia.evaluation
#print axioms Selmer.Inertia.dyadic
