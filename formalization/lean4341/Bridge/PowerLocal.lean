import Bridge.Leading

/-!
# Connecting values for arbitrary Frobenius labels

For a twist of order p^(a+1), let the inertia generator have label s = p^j.
A numerator x at denominator π^s is fixed precisely when its twisted differences
are divisible by π^s. Their next digits give the residual connecting values.
Unlike Leading.Boundary, the Frobenius label n need not be divisible by s.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.PowerLocal
open Selmer Cyclo WidthTwo Leading

variable {p a i j N : ℕ} [Fact p.Prime]
  {J : Type*} [CommRing J] [StarRing J]
  (C : Cyclo.Data J (ZMod p) N) (hN : N = p^(a+1))
  (primitive : IsPrimitiveRoot C.u N) (odd : 3 ≤ p) (hj : j ≤ a)

/-- Divisibility by π^s, together with the residue after division. -/
def Digit (s : ℕ) (w : J) (v : ZMod p) : Prop :=
  ∃ z : J, C.π^s * z = w ∧ C.ρ z = v

theorem digit_congr {s : ℕ} {w w' : J} (h : C.π^(s+1) ∣ w - w') (v : ZMod p) :
    Digit C s w v ↔ Digit C s w' v := by
  obtain ⟨t,ht⟩ := h
  rw [pow_succ,mul_assoc] at ht
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z - C.π*t,by rw [mul_sub,← ht,hz,sub_sub_cancel],by simp [C.pi_zero]⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z + C.π*t,by rw [mul_add,← ht,hz,add_sub_cancel],by simp [C.pi_zero]⟩

theorem digit_exact (s : ℕ) (x : J) (v : ZMod p) :
    Digit C s (C.π^s * x) v ↔ v = C.ρ x := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact congrArg C.ρ (C.cancel s hz)
  · rintro rfl
    exact ⟨x,rfl,rfl⟩

/-- Strip a factor of smaller valuation from the twisted difference. -/
theorem digit_strip {s r : ℕ} (hrs : r ≤ s) (d : J) (hd : IsUnit d)
    (x : J) (v : ZMod p) :
    Digit C s (C.π^r * d * x) v ↔
      ∃ y, x = C.π^(s-r) * y ∧ v = C.ρ d * C.ρ y := by
  have hpow : C.π^s = C.π^r * C.π^(s-r) := by rw [← pow_add,Nat.add_sub_of_le hrs]
  have he (y : J) : C.π^r * d * (C.π^(s-r) * y) = C.π^s * (d*y) := by
    rw [hpow]
    ring
  constructor
  · intro h
    have hcopy := h
    obtain ⟨z,hz,_⟩ := hcopy
    rw [hpow,mul_assoc,mul_assoc] at hz
    obtain ⟨y,hy⟩ := hd.dvd_mul_left.mp
      (show C.π^(s-r) ∣ d*x from ⟨z,(C.cancel r hz).symm⟩)
    refine ⟨y,hy,?_⟩
    rwa [hy,he,digit_exact,map_mul] at h
  · rintro ⟨y,rfl,hv⟩
    rwa [he,digit_exact,map_mul]

variable [IsDomain J]

include hN primitive odd hj in
theorem precision_dvd {w : J} (hw : (p : J) ∣ w) : C.π^(p^j+1) ∣ w := by
  apply (C.ker _ _).mp
  obtain ⟨z,rfl⟩ := hw
  rw [map_mul,map_natCast,vanishes C hN primitive odd hj,zero_mul]

include hN primitive odd hj in
theorem digit_scalar (n : ℕ) (x y : J) (h : (p : J) ∣ y - x) (v : ZMod p) :
    Digit C (p^j) (star C.u ^ n * y - x) v ↔
      Digit C (p^j) ((star C.u ^ n - 1)*x) v := by
  apply digit_congr
  rw [show star C.u ^ n * y - x - (star C.u ^ n - 1)*x =
    star C.u ^ n * (y - x) by ring]
  exact dvd_mul_of_dvd_right (precision_dvd C hN primitive odd hj h) _

include hN primitive odd hj in
theorem leading_unit (b : ℕ) (hb : ¬ p ∣ b) :
    ∃ d : J, star C.u ^ (p^j*b) - 1 = C.π^(p^j) * d ∧
      C.ρ d = -(b : ZMod p) ∧ IsUnit d := by
  obtain ⟨d,hd,he⟩ := (value_iff C hN primitive odd hj b 1 1
    (by rw [sub_self]; exact dvd_zero _) (-(b : ZMod p))).mpr (by simp)
  rw [mul_one] at hd
  refine ⟨d,hd.symm,he,C.unit d ?_⟩
  rw [he]
  exact neg_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff b p).mp hb)

/-- If the Frobenius label is not divisible by the inertia label, its
first nonzero p-adic digit occurs at a strictly smaller exponent. -/
theorem lower_label {n : ℕ} (h : ¬ p^j ∣ n) :
    ∃ i b : ℕ, i < j ∧ ¬ p ∣ b ∧ n = p^i * b := by
  have hp := Fact.out (p := p.Prime)
  have hn : n ≠ 0 := fun e => h (e.symm ▸ dvd_zero _)
  obtain ⟨i,b,hb,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  exact ⟨i,b,lt_of_not_ge (fun he => h (dvd_mul_of_dvd_left (pow_dvd_pow _ he) _)),hb,rfl⟩

include hN primitive odd hj in
theorem lower_digit (hi : i < j) (b : ℕ) (hb : ¬ p ∣ b)
    (x y : J) (h : (p : J) ∣ y - x) (v : ZMod p) :
    Digit C (p^j) (star C.u ^ (p^i*b) * y - x) v ↔
      ∃ z, x = C.π^(p^j-p^i) * z ∧ v = -(b : ZMod p) * C.ρ z := by
  obtain ⟨d,hd,he,hu⟩ := leading_unit C hN primitive odd (hi.le.trans hj) b hb
  have hrs := Nat.pow_lt_pow_right (Fact.out (p := p.Prime)).one_lt hi
  rw [digit_scalar C hN primitive odd hj _ _ _ h,hd,digit_strip C hrs.le d hu,he]

/-- Values at Frobenius and a generator of the inertia image, in that order.
The argument n is the full Frobenius label, before dividing by s. -/
def Boundary₂ (s n : ℕ) (F T : (Fin 2 → J) → (Fin 2 → J)) (v : Local (ZMod p)) : Prop :=
  ∃ x : Fin 2 → J,
    Digit C s (star C.u ^ n * F x 0 - x 0) v.1.1 ∧
    Digit C s (star C.u ^ n * F x 1 - x 1) v.1.2 ∧
    Value C s 1 (x 0) (T x 0) v.2.1 ∧
    Value C s 1 (x 1) (T x 1) v.2.2

variable (F T : (Fin 2 → J) → (Fin 2 → J))
  (hF : ∀ x k, (p : J) ∣ F x k - x k) (hT : ∀ x k, (p : J) ∣ T x k - x k)

include hN primitive odd hj hF hT in
theorem ineffective_plane {n : ℕ} (hn : ¬ p^j ∣ n) (v : Local (ZMod p)) :
    Boundary₂ C (p^j) n F T v ↔ v ∈ U (ZMod p) := by
  obtain ⟨i,b,hi,hb,rfl⟩ := lower_label hn
  have hf (x) (k) (u) := lower_digit C hN primitive odd hj hi b hb _ _ (hF x k) u
  have ht (x) (k) (u) := value_iff C hN primitive odd hj 1 _ _ (hT x k) u
  have hrs := Nat.pow_lt_pow_right (Fact.out (p := p.Prime)).one_lt hi
  have hz (y : J) : C.ρ (C.π^(p^j-p^i) * y) = 0 := by
    rw [map_mul,map_pow,C.pi_zero,zero_pow (by omega),zero_mul]
  simp only [Boundary₂,hf,ht,Nat.cast_one,neg_one_mul,mem_U,Prod.ext_iff,
    Prod.fst_zero,Prod.snd_zero]
  constructor
  · rintro ⟨x,⟨y,hy,_⟩,⟨z,hz',_⟩,h₀,h₁⟩
    rw [h₀,h₁,hy,hz',hz,hz,neg_zero]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h₀,h₁⟩
    have hne : -(b : ZMod p) ≠ 0 := neg_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff b p).mp hb)
    obtain ⟨y,hy⟩ := C.surj (v.1.1 / -(b : ZMod p))
    obtain ⟨z,hz'⟩ := C.surj (v.1.2 / -(b : ZMod p))
    refine ⟨![C.π^(p^j-p^i) * y,C.π^(p^j-p^i) * z],
      ⟨y,rfl,?_⟩,⟨z,rfl,?_⟩,?_,?_⟩
    · rw [hy,mul_div_cancel₀ _ hne]
    · rw [hz',mul_div_cancel₀ _ hne]
    · simpa only [Matrix.cons_val_zero,hz,neg_zero] using h₀
    · simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,hz,neg_zero] using h₁

include hN primitive odd hj hF hT in
/-- Full width-two test at denominator π^(p^j). The effective branch is
definitionally the original Leading.Boundary after dividing the label. -/
theorem width_two (n : ℕ) (v : Local (ZMod p)) :
    Boundary₂ C (p^j) n F T v ↔
      v ∈ (if p^j ∣ n then W ((n / p^j : ℕ) : ZMod p) else U (ZMod p)) := by
  split
  · rename_i hn
    have h := graph C hN primitive odd hj (n / p^j) F T hF hT v
    change Boundary₂ C (p^j) (p^j * (n / p^j)) F T v ↔ _ at h
    rwa [Nat.mul_div_cancel' hn] at h
  · rename_i hn
    exact ineffective_plane C hN primitive odd hj F T hF hT hn v

open OAI.NumberTheory.RankCircuits.XL North Gal
section Elliptic
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (q : Nat.Primes)
  (d r : ℕ) (g τ : GQ)
  (hg : (Tate.rep E q).bar.rho g = 1)
  (hτ : (Tate.rep E q).bar.rho τ = 1)
  (hq : 3 ≤ q.val) (hr : r ≤ d)

def image₂ (n : ℕ) : Set (Local (ZMod q)) :=
  let D := Coef.standard q.val d
  {v | Boundary₂ D.C (q.val^r) n (transport E q D g) (transport E q D τ) v}

include hq hr hg hτ in
theorem width_two_image (n : ℕ) :
    image₂ E q d r g τ n =
      ↑(if q.val^r ∣ n then W ((n / q.val^r : ℕ) : ZMod q) else U (ZMod q)) := by
  let D := Coef.standard q.val d
  ext v
  exact width_two D.C rfl D.primitive hq hr _ _
    (residual E q D g hg) (residual E q D τ hτ) n v

include hq hr hg hτ in
theorem ineffective_image {n : ℕ} (hn : ¬ q.val^r ∣ n) :
    image₂ E q d r g τ n = ↑(U (ZMod q)) := by
  rw [width_two_image E q d r g τ hg hτ hq hr,ite_eq_right hn]

end Elliptic
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.width_two_image
#print axioms ECPoints.PowerLocal.ineffective_image
