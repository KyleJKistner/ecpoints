import ECPoints.DyadicLaw
import Mathlib.Tactic.Ring

/-!
# The input to the dyadic table from the discriminant equation

The triple is normalized and represents a potentially good curve. The
exponents of a vanishing invariant may be any sufficiently large finite
sentinel. The unused odd residue in such a position can be chosen freely.
-/
namespace ECPoints.Dyadic
open Row LocalProduct
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

private theorem unit_at_min {i m k : ℕ} (hm : m ≤ i) (hk : m ≤ k)
    (x : ℤ) (hx : i ≤ k → x % 2 = 1) :
    (2^(i-m) * x) % 2 = if i = m then 1 else 0 := by
  split
  · subst i
    simpa using hx hk
  · have hi : i - m = (i - m - 1) + 1 := by omega
    rw [hi,pow_succ,mul_assoc,mul_left_comm]
    exact Int.mul_emod_right _ _

/-- Of the three powers of 2, exactly two have the lowest exponent. -/
theorem minimum_twice {i j k : ℕ} {x y z : ℤ} (hx : i ≤ k → x % 2 = 1)
    (hy : j ≤ k → y % 2 = 1) (hz : z % 2 = 1)
    (e : 2^i * x - 2^j * y = 2^k * z) :
    (i = j ∧ i < k) ∨ (i ≠ j ∧ min i j = k) := by
  let m := min (min i j) k
  have mi : m ≤ i := by unfold m; omega
  have mj : m ≤ j := by unfold m; omega
  have mk : m ≤ k := by unfold m; omega
  have h : 2^(i-m) * x - 2^(j-m) * y = 2^(k-m) * z := by
    apply mul_left_cancel₀ (pow_ne_zero m (show (2 : ℤ) ≠ 0 by decide))
    rw [mul_sub,← mul_assoc,← mul_assoc,← mul_assoc,← pow_add,← pow_add,← pow_add,
      Nat.add_sub_of_le mi,Nat.add_sub_of_le mj,Nat.add_sub_of_le mk]
    exact e
  have a := unit_at_min mi mk x hx
  have b := unit_at_min mj mk y hy
  have c := unit_at_min mk mk z (fun _ => hz)
  have eq : m = min (min i j) k := rfl
  split_ifs at a b c <;> omega

/-- Odd unit conditions beyond the right hand exponent are unnecessary. -/
theorem admissible_of_discriminant {d b a : ℕ} {X Y Z : ℤ}
    (potential : d ≤ 3*a)
    (ux : 3*a ≤ 6+d → X % 2 = 1) (uy : 2*b ≤ 6+d → Y % 2 = 1) (uz : Z % 2 = 1)
    (disc : 2^(3*a)*X^3 - 2^(2*b)*Y^2 = 27*2^(6+d)*Z) :
    admissible d b a = true := by
  have x : 3*a ≤ 6+d → X^3 % 2 = 1 := by
    intro h
    simpa only [one_pow, Int.one_emod] using
      (show X^3 % 2 = 1^3 % 2 from (show X ≡ 1 [ZMOD 2] from ux h).pow 3)
  have y : 2*b ≤ 6+d → Y^2 % 2 = 1 := by
    intro h
    simpa only [one_pow, Int.one_emod] using
      (show Y^2 % 2 = 1^2 % 2 from (show Y ≡ 1 [ZMOD 2] from uy h).pow 2)
  have z : (27 * Z) % 2 = 1 := by omega
  rw [mul_comm 27, mul_assoc ((2:ℤ)^(6+d))] at disc
  have h := minimum_twice x y z disc
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  split_ifs <;> simp only [decide_eq_true_eq, beq_iff_eq] <;> omega

/-- Which normalized triples can ask for a discriminant congruence? -/
def requests (d b a : ℕ) : Bool :=
  match classify d b a with
  | some r764 => d == 7 && b == 6 && a == 4
  | some r864 => d == 8 && b == 6 && a == 4
  | some r964 => d == 9 && b == 6 && a == 4
  | _ => true

theorem requests_all (d : Fin 12) (b : Fin 10) (a : Fin 8) :
    requests d b a = true := by
  revert d b a
  decide +kernel

private theorem unit_congruence {q u : ℤ} {x y z : ℕ} {X Y Z : ℤ}
    (hx : X ≡ (x:ℤ) [ZMOD 64]) (hy' : Y ≡ (y:ℤ) [ZMOD 64])
    (hz : Z ≡ (z:ℤ) [ZMOD 4]) (dv : q ∣ 64) (dw : q ∣ u * 4)
    (h : X^3 = Y^2 + u*Z) :
    (x:ℤ)^3 ≡ (y:ℤ)^2 + u*z [ZMOD q] := by
  apply ((hx.of_dvd dv).pow 3).symm.trans
  rw [h]
  exact ((hy'.of_dvd dv).pow 2).add ((hz.mul_left' (c := u)).of_dvd dw)

/-- The precise dyadic tests follow from the invariant equation, including
the 7, 8 and 9 rows for which plain valuation checks do not suffice. -/
theorem compatible_of_discriminant {d b a x y z : ℕ} {X Y Z : ℤ}
    (hd : d < 12)
    (hx : 3*a ≤ 6+d → X ≡ (x:ℤ) [ZMOD 64])
    (hy' : 2*b ≤ 6+d → Y ≡ (y:ℤ) [ZMOD 64]) (hz : Z ≡ (z:ℤ) [ZMOD 4])
    (disc : 2^(3*a)*X^3 - 2^(2*b)*Y^2 = 27*2^(6+d)*Z) :
    compatible (rowAt d b a) x y z = true := by
  have h := requests_all ⟨d,hd⟩ ⟨min b 9,by omega⟩ ⟨min a 7,by omega⟩
  change requests d (min b 9) (min a 7) = true at h
  unfold rowAt
  unfold requests at h
  cases e : classify d (min b 9) (min a 7) with
  | none => rfl
  | some r =>
    rw [e] at h
    cases r <;> try rfl
    all_goals
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨rfl, hb⟩, ha⟩ := h
      have : b = 6 := by omega
      subst b
      have : a = 4 := by omega
      subst a
      norm_num at disc
      simp only [Option.getD_some,compatible,beq_iff_eq]
    · have c := unit_congruence (q := 4) (u := 54) (hx (by decide)) (hy' (by decide)) hz
        (by decide) (by decide) (by omega)
      unfold Int.ModEq at c
      exact_mod_cast (by simpa [pow_succ] using c :
        ((x:ℤ)*x*x)%4 = ((y:ℤ)*y + 54*z)%4)
    · have c := unit_congruence (q := 16) (u := 216) (hx (by decide)) (hy' (by decide)) hz
        (by decide) (by decide) (by omega)
      unfold Int.ModEq at c
      exact_mod_cast (by simpa [pow_succ] using c :
        ((x:ℤ)*x*x)%16 = ((y:ℤ)*y + 216*z)%16)
    · have c := unit_congruence (q := 16) (u := 108) (hx (by decide)) (hy' (by decide)) hz
        (by decide) (by decide) (by omega)
      unfold Int.ModEq at c
      exact_mod_cast (by simpa [pow_succ] using c :
        ((x:ℤ)*x*x)%16 = ((y:ℤ)*y + 108*z)%16)

/-- One consolidated implication. In the row in which the unramified twist
changes sign the six quadratic terms vanish, for either possible cubic sign. -/
theorem law_of_discriminant {d b a x y z : ℕ} {X Y Z : ℤ}
    (norm : d < 12 ∨ b < 6 ∨ a < 4) (potential : d ≤ 3*a)
    (hx : 3*a ≤ 6+d → X ≡ (x:ℤ) [ZMOD 64])
    (hy' : 2*b ≤ 6+d → Y ≡ (y:ℤ) [ZMOD 64]) (hz : Z ≡ (z:ℤ) [ZMOD 4])
    (disc : 2^(3*a)*X^3 - 2^(2*b)*Y^2 = 27*2^(6+d)*Z)
    (bx : x < 64) (by' : y < 64) (bz : z < 4)
    (ox : x % 2 = 1) (oy : y % 2 = 1) (oz : z % 2 = 1)
    (hsw : W (rowAt d b a) x y z 1 ≠ W (rowAt d b a) x y z 5) (neg : Bool) :
    let r := rowAt d b a
    classify d (min b 9) (min a 7) = some r ∧
    shifted d (min b 9) (min a 7) = some (twice r) ∧
    LocalLaw 2 (dyadicMass r (twice r) x y z neg) := by
  have hdisc := admissible_of_discriminant potential
    (fun h => by have u := hx h; unfold Int.ModEq at u; omega)
    (fun h => by have u := hy' h; unfold Int.ModEq at u; omega)
    (by unfold Int.ModEq at hz; omega) disc
  have hc := compatible_of_discriminant (normalized norm hdisc).1 hx hy' hz disc
  have e := dyadic_law norm hdisc bx by' bz ox oy oz hc hsw neg
  exact ⟨e.1,e.2.1,e.2.2.2⟩

end ECPoints.Dyadic
