import Selmer.GeoControl

/-!
# Dividing rational points away from the residual characteristic

Suppose a finite-index subgroup admits divisions of every order by an
isogeny φ. If some φ-power of a geometric point is rational, it differs
from a rational point by φ-primary torsion. Repeated cosets give this
correction without any prime-to-p assumption on the index.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Away

variable {A : Type*} [AddCommGroup A] (H : AddSubgroup A) (φ : AddMonoid.End A)

/-- The subgroup need not be invariant under the isogeny. -/
def Deep : Prop :=
  ∃ U : AddSubgroup H, Finite (H ⧸ U) ∧
    ∀ x ∈ U, ∀ n : ℕ, ∃ y : H, (φ ^ n) y.val = x.val

/-- Typical input from an open local lattice at a place away from p. -/
def Lattice (p : ℕ) : Prop :=
  ∃ U : AddSubgroup H, Finite (H ⧸ U) ∧ ∀ x ∈ U, ∃ y ∈ U, p • y = x

theorem of_isogeny (U : AddSubgroup H) [Finite (H ⧸ U)]
    (div : ∀ x ∈ U, ∃ y ∈ U, φ y.val = x.val) : Deep H φ := by
  refine ⟨U,inferInstance,fun x hx n => ?_⟩
  induction n generalizing x with
  | zero => exact ⟨x,by rw [pow_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,e⟩ := div x hx
    obtain ⟨z,hz⟩ := ih y hy
    refine ⟨z,?_⟩
    rw [pow_succ']
    exact (congrArg φ hz).trans e

variable (stable : ∀ x ∈ H, φ x ∈ H)

include stable in
theorem stable_power (x : A) (hx : x ∈ H) (n : ℕ) : (φ ^ n) x ∈ H := by
  induction n with
  | zero => rw [pow_zero]; exact hx
  | succ n ih => rw [pow_succ']; exact stable _ ih

include stable in
/-- The cyclotomic relation factors multiplication by p through φ
on rational points. The initial preimage z need only be geometric. -/
theorem cyclotomic_division {p : ℕ} (onto : Function.Surjective φ)
    (root : (φ + 1) ^ p = 1) (x : H) : ∃ y : H, φ y.val = p • x.val := by
  obtain ⟨z,hz⟩ := onto x.val
  have step (n : ℕ) : ∃ y : H, ((φ + 1) ^ n) z = z + n • x.val + φ y.val := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      refine ⟨n • x + (⟨φ y.val,stable _ y.property⟩ : H) + y,?_⟩
      rw [pow_succ']
      change φ (((φ + 1) ^ n) z) + ((φ + 1) ^ n) z =
        z + (n+1) • x.val + φ (n • x.val + φ y.val + y.val)
      rw [hy,map_add,map_add,hz,succ_nsmul,map_add,map_add]
      abel
  obtain ⟨y,hy⟩ := step p
  rw [root] at hy
  change z = z + p • x.val + φ y.val at hy
  have e : p • x.val + φ y.val = 0 := add_left_cancel (by
    rw [← add_assoc,← hy,add_zero])
  exact ⟨-y,by change φ (-y.val) = _; rw [map_neg]; exact (eq_neg_of_add_eq_zero_left e).symm⟩

include stable in
theorem of_lattice {p : ℕ} (onto : Function.Surjective φ) (root : (φ + 1) ^ p = 1)
    (lat : Lattice H p) : Deep H φ := by
  obtain ⟨U,fin,div⟩ := lat
  refine ⟨U,fin,fun x hx n => ?_⟩
  induction n generalizing x with
  | zero => exact ⟨x,by rw [pow_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,rfl⟩ := div x hx
    obtain ⟨z,hz⟩ := ih y hy
    obtain ⟨w,hw⟩ := cyclotomic_division H φ stable onto root z
    refine ⟨w,?_⟩
    rw [pow_succ]
    change (φ ^ n) (φ w.val) = p • y.val
    rw [hw,map_nsmul,hz]

include stable in
theorem correct (deep : Deep H φ) (a : A) (n : ℕ) (ha : (φ ^ n) a ∈ H) :
    ∃ y : H, ∃ m : ℕ, (φ ^ m) (a - y.val) = 0 := by
  obtain ⟨U,fin,div⟩ := deep
  let t (i : ℕ) := i * n + n
  have mem (k : ℕ) (hk : n ≤ k) : (φ ^ k) a ∈ H := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hk
    rw [hd,add_comm,pow_add]
    exact stable_power H φ stable _ ha d
  let x (i : ℕ) : H := ⟨(φ ^ t i) a,mem _ (Nat.le_add_left _ _)⟩
  let q := QuotientAddGroup.mk' U
  obtain ⟨i,j,lt,e⟩ : ∃ i j : ℕ, i < j ∧ q (x i) = q (x j) := by
    obtain ⟨i,j,ne,h⟩ : ∃ i j : ℕ, i ≠ j ∧ q (x i) = q (x j) := by
      simpa [Function.Injective, and_comm] using not_injective_infinite_finite (fun i => q (x i))
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i,j,lt,h⟩
    · exact ⟨j,i,gt,h.symm⟩
  have sub : x i - x j ∈ U :=
    (QuotientAddGroup.eq_zero_iff _).mp (by change q (x i - x j) = 0; rw [map_sub,e,sub_self])
  obtain ⟨b,hb⟩ := div _ sub (t i)
  have gap : t i + n ≤ t j := by
    have le := Nat.mul_le_mul_right n (show i+1 ≤ j from lt)
    rw [Nat.succ_mul] at le
    exact Nat.add_le_add_right le n
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le gap
  rw [add_assoc] at hl
  have eq : (φ ^ t i) b.val = (φ ^ t i) a - (φ ^ t j) a := hb
  refine ⟨b + ⟨(φ ^ (n + l)) a,mem _ (Nat.le_add_right _ _)⟩,t i,?_⟩
  change (φ ^ t i) (a - (b.val + (φ ^ (n + l)) a)) = 0
  rw [map_sub,map_add,eq,hl,pow_add φ (t i) (n + l)]
  change _ - (_ - (φ ^ t i) ((φ ^ (n+l)) a) + _) = 0
  rw [sub_add_cancel,sub_self]

end Selmer.KummerPreimage.Away

#print axioms Selmer.KummerPreimage.Away.of_isogeny
#print axioms Selmer.KummerPreimage.Away.of_lattice
#print axioms Selmer.KummerPreimage.Away.correct
