import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# The number of full-length directions in an arbitrary finite abelian group

The level index j here starts at 0 and tests elements of order p^(j+1).
No cyclic decomposition or assumption about an average is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace ECPoints.Profile
variable (A : Type*) [AddCommGroup A] (p j : ℕ)

def T : AddSubgroup A := (nsmulAddMonoidHom (p^j) : A →+ A).ker

theorem torsion (x : A) : x ∈ T A p j ↔ p^j • x = 0 := Iff.rfl

theorem nested {i j : ℕ} (h : i ≤ j) : T A p i ≤ T A p j := by
  intro x hx
  rw [torsion,← addOrderOf_dvd_iff_nsmul_eq_zero] at hx ⊢
  exact hx.trans (pow_dvd_pow p h)

def topMap : T A p (j+1) →+ A :=
  (nsmulAddMonoidHom (p^j)).comp (T A p (j+1)).subtype

def U : AddSubgroup A := (topMap A p j).range

def size := Nat.card (T A p j)
def width := Nat.card (U A p j)
def exactCount := Nat.card {x : A // addOrderOf x = p^(j+1)}

theorem width_mono [Finite A] : Antitone (width A p) := by
  apply antitone_nat_of_succ_le
  intro n
  apply AddSubgroup.card_le_of_le
  rintro x ⟨y,rfl⟩
  have hy : p • (y:A) ∈ T A p (n+1) := by
    rw [torsion,← mul_smul,← pow_succ]
    exact y.property
  refine ⟨⟨_,hy⟩,?_⟩
  change p^n • p • (y:A) = p^(n+1) • (y:A)
  rw [← mul_smul,pow_succ]

def kernelEquiv : (topMap A p j).ker ≃ T A p j where
  toFun x := ⟨x.val.val,x.property⟩
  invFun y := ⟨⟨y.val,nested A p (Nat.le_succ j) y.property⟩,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem size_succ : size A p (j+1) = size A p j * width A p j := by
  unfold size width U
  rw [← Nat.card_congr (kernelEquiv A p j),
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (topMap A p j)).toEquiv]
  exact (AddSubgroup.card_mul_index _).symm

theorem size_zero : size A p 0 = 1 := by
  have h : T A p 0 = ⊥ := by ext; simp [torsion]
  unfold size
  rw [h]
  simp

theorem exact_iff (hp : p.Prime) (x : A) :
    addOrderOf x = p^(j+1) ↔ x ∈ T A p (j+1) ∧ x ∉ T A p j := by
  rw [torsion,torsion,← addOrderOf_dvd_iff_nsmul_eq_zero,
    ← addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · rintro h
    rw [h]
    exact ⟨dvd_refl _,fun e =>
      not_le.mpr (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self j))
        (Nat.le_of_dvd (pow_pos hp.pos _) e)⟩
  rintro ⟨hd,hn⟩
  obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow hp).mp hd
  have lt : j < i := by
    by_contra! h
    apply hn; rw [e]; exact pow_dvd_pow p h
  rw [e,show i = j+1 by omega]

theorem exact_formula [Finite A] (hp : p.Prime) :
    exactCount A p j = size A p j * (width A p j - 1) := by
  classical
  let S := T A p (j+1)
  let P : S → Prop := fun y => (y:A) ∈ T A p j
  let e : {x : A // addOrderOf x = p^(j+1)} ≃ {x : S // ¬P x} :=
    { toFun := fun x => ⟨⟨x.val,((exact_iff A p j hp _).mp x.property).1⟩,
        ((exact_iff A p j hp _).mp x.property).2⟩
      invFun := fun y => ⟨y.val.val,(exact_iff A p j hp _).mpr ⟨y.val.property,y.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let u : {x : S // P x} ≃ T A p j :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun y => ⟨⟨y.val,nested A p (Nat.le_succ j) y.property⟩,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ := Fintype.ofFinite A
  have cm : Nat.card {x : S // ¬P x} = Nat.card S - Nat.card {x : S // P x} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]
  rw [exactCount,Nat.card_congr e,cm,Nat.card_congr u]
  change size A p (j+1) - size A p j = _
  rw [size_succ,Nat.mul_sub,Nat.mul_one]


theorem size_lower [Finite A] (j : ℕ) :
    (width A p j)^j ≤ size A p j := by
  induction j with
  | zero => simp [size_zero]
  | succ j ih =>
    rw [pow_succ,size_succ]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (width_mono A p (Nat.le_succ j)) j).trans ih) (width_mono A p (Nat.le_succ j))

def threshold (p j : ℕ) := (p-1)*p^j * (p^(j+1)+p^j)

theorem threshold_eq (p j : ℕ) :
    threshold p j = (p^2)^j * (p^2-1) := by
  have diff : (p-1)*(p+1) = p^2-1 := by
    cases p with
    | zero => decide
    | succ p =>
      rw [Nat.add_sub_cancel]
      rw [show (p+1)^2 = p*(p+1+1)+1 by ring,Nat.add_sub_cancel]
  unfold threshold
  rw [pow_succ]
  all_goals
    rw [show p^j*p+p^j = p^j*(p+1) by ring,← diff,pow_right_comm]
    ring

theorem lower [Finite A] (hp : p.Prime) (hw : p^2 ≤ width A p j) :
    threshold p j ≤ exactCount A p j := by
  rw [threshold_eq,exact_formula _ _ _ hp]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left hw j).trans (size_lower _ _ _))
      (Nat.sub_le_sub_right hw _)

theorem size_window [Finite A] (k m : ℕ) :
    size A p (k+m) ≤ size A p k * (width A p k)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,size_succ,pow_succ,← mul_assoc]
    exact Nat.mul_le_mul ih (width_mono A p (by omega))

theorem upper [Finite A] (hp : p.Prime) {k M : ℕ}
    (hkj : k ≤ j) (hs : width A p 0 ≤ M) (hw : width A p k ≤ p) :
    exactCount A p j ≤ M^k * p^(j-k) * (p-1) := by
  have h₁ : size A p k ≤ M^k := by
    have e := size_window A p 0 k
    rw [zero_add,size_zero,one_mul] at e
    exact e.trans (Nat.pow_le_pow_left hs _)
  have h₂ := size_window A p k (j-k)
  rw [Nat.add_sub_of_le hkj] at h₂
  rw [exact_formula _ _ _ hp]
  exact Nat.mul_le_mul (h₂.trans (Nat.mul_le_mul h₁ (Nat.pow_le_pow_left hw _)))
    (Nat.sub_le_sub_right ((width_mono A p hkj).trans hw) _)

end ECPoints.Profile
#print axioms ECPoints.Profile.exact_formula
#print axioms ECPoints.Profile.lower
#print axioms ECPoints.Profile.upper
