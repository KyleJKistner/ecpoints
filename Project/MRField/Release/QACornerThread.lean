import MRField.Release.QACornerGap
import MRField.Cohomology

/-! A test on cochains at finite level need only lift its
parameter-primary elements by a single step. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace QACorner
open MRField

theorem thread {V : Type} [AddCommGroup V] (d : AddMonoid.End V)
    (H : AddSubgroup V) (closed : ∀ x ∈ H, d x ∈ H)
    (step : ∀ j x, x ∈ H → (d^j) x = 0 → ∃ y ∈ H, d y = x)
    {n : ℕ} {x : V} (hx : x ∈ H) (kill : (d^n) x = 0) :
    ∃ f : ℕ → V, f 0 = 0 ∧ (∀ i, d (f (i+1)) = f i) ∧
      (∀ i, f i ∈ H) ∧ f n = x := by
  let T := {u : V // u ∈ H ∧ ∃ j : ℕ, (d^j) u = 0}
  have forward (u : T) : ∃ v : T, d v.val = u.val := by
    obtain ⟨j,hj⟩ := u.property.2
    obtain ⟨v,hv,ev⟩ := step j u.val u.property.1 hj
    exact ⟨⟨v,hv,j+1,by rw [pow_succ,end_mul,ev,hj]⟩,ev⟩
  choose advance eq using forward
  let a : T := ⟨x,hx,n,kill⟩
  let f := fun i : ℕ => if i ≤ n then (d^(n-i)) x else (advance^[i-n] a).val
  have above (j : ℕ) : f (n+j) = (advance^[j] a).val := by
    cases j with
    | zero => simp [f,a]; rfl
    | succ j => simp only [f,ite_eq_right (show ¬n+(j+1) ≤ n by omega),Nat.add_sub_cancel_left]
  have below (j : ℕ) (hj : j ≤ n) : f j = (d^(n-j)) x := ite_eq_left hj
  refine ⟨f,by rw [below 0 (Nat.zero_le _),Nat.sub_zero,kill],?_,?_,?_⟩
  · intro i
    by_cases low : i < n
    · rw [below _ low,below _ low.le,← end_mul,← pow_succ',show n-(i+1)+1 = n-i by omega]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
    rw [Nat.add_assoc,above,above,Function.iterate_succ_apply',eq]
  · intro i
    by_cases low : i ≤ n
    · rw [below i low]
      generalize n-i = j
      induction j with
      | zero => rw [pow_zero]; exact hx
      | succ j ih => rw [pow_succ',end_mul]; exact closed _ ih
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge low)
    rw [above]
    exact (advance^[j] a).property.1
  rw [below _ (le_refl n),Nat.sub_self,pow_zero]
  rfl

/-- A test on actual local cochains, with stability and division required
only for the elements in the finite parameter kernels. -/
structure LocalRule {M : Type} [AddCommGroup M] (D : AddMonoid.End M) (A : Type) where
  test : AddSubgroup (A → M)
  closed : ∀ x ∈ test, pointwise D x ∈ test
  step : ∀ j x, x ∈ test → (pointwise D ^ j) x = 0 → ∃ y ∈ test, pointwise D y = x

namespace Readings
variable {R U M : Type} [CommRing R] [AddCommGroup M] [AddCommGroup U] [Module R U]
    {π : R} {D : AddMonoid.End M} (r : Readings π U D)

def Complete : Prop :=
  ∀ f : ℕ → M, f 0 = 0 → (∀ i, D (f (i+1)) = f i) → ∃ u, ∀ i, r.value i u = f i

theorem lift_test (complete : r.Complete) {A : Type} (d : LocalRule D A)
    {n : ℕ} {x : A → M} (hx : x ∈ d.test) (kill : ∀ g, (D^n) (x g) = 0) :
    ∃ u : A → U, (∀ i, r.value i ∘ u ∈ d.test) ∧ ∀ g, x g = r.value n (u g) := by
  have k : (pointwise D ^ n) x = 0 := by
    funext g
    rw [pointwise_power,kill]
    rfl
  obtain ⟨f,h₀,hf,mem,eq⟩ := thread _ _ d.closed d.step hx k
  choose u eu using fun g => complete (fun i => f i g) (congrFun h₀ g)
    (fun i => congrFun (hf i) g)
  refine ⟨u,fun i => ?_,fun g => (congrFun eq g).symm.trans (eu g n).symm⟩
  rw [show r.value i ∘ u = f i from funext fun g => eu g i]
  exact mem i

end Readings
end QACorner
#print axioms QACorner.thread
#print axioms QACorner.Readings.lift_test
