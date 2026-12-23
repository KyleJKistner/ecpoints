import MRField.Release.QACornerThread

/-!
# Saturated integral conditions from the actual finite-level tests

One-step stability suffices for the full cyclotomic scalar action.
Saturation is a consequence of the transition to a higher reading,
independent of divisibility of arbitrary local classes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QACorner
open MRField MRChecks Polynomial
variable {p t : ℕ} [Fact p.Prime]
local notation "R" => Coeff.O p t
local notation "π" => Coeff.pi p t

theorem scalar_mem {U : Type} [AddCommGroup U] [Module (Coeff.O p t) U] (H : AddSubgroup U)
    (stable : ∀ x ∈ H, π • x ∈ H) (r : R) {u : U} (hu : u ∈ H) : r • u ∈ H := by
  have powers (i : ℕ) : Coeff.z p t ^ i • u ∈ H := by
    induction i with
    | zero => rwa [pow_zero,one_smul]
    | succ i ih =>
      rw [pow_succ' (Coeff.z p t) i,mul_smul]
      simpa only [Coeff.pi,sub_smul,one_smul,sub_add_cancel] using H.add_mem (stable _ ih) ih
  let := Coeff.rat_cyc (p^(t+1))
  obtain ⟨a,rfl⟩ := (Coeff.primitive p t).integralPowerBasisOfPrimePow.exists_eq_aeval' r
  rw [Coeff.basis_gen]
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,add_smul]; exact H.add_mem ha hb
  | monomial i c =>
    rw [aeval_monomial,mul_smul]
    change (c : R) • Coeff.z p t ^ i • u ∈ H
    rw [Int.cast_smul_eq_zsmul]
    exact H.zsmul_mem (powers i) c

namespace Readings
variable {U M A : Type} [AddCommGroup U] [Module (Coeff.O p t) U] [AddCommGroup M]
    {D : AddMonoid.End M} (q : Readings (Coeff.pi p t) U D) (r : LocalRule D A)

theorem scale (n k : ℕ) (u : U) : q.value n (π^k • u) = (D^k) (q.value n u) := by
  induction k with
  | zero => rw [pow_zero,one_smul,pow_zero]; rfl
  | succ k ih => rw [pow_succ' π,mul_smul,q.step,ih,pow_succ' D,end_mul]

def accepted : AddSubgroup (A → U) where
  carrier := {u | ∀ n, q.value n ∘ u ∈ r.test}
  zero_mem' := by
    intro n
    rw [show q.value n ∘ (0 : A → U) = 0 from funext fun _ => map_zero _]
    exact r.test.zero_mem
  add_mem' := by
    intro x y hx hy n
    rw [show q.value n ∘ (x+y) = q.value n ∘ x + q.value n ∘ y from
      funext fun _ => map_add _ _ _]
    exact r.test.add_mem (hx n) (hy n)
  neg_mem' := by
    intro x hx n
    rw [show q.value n ∘ (-x) = -(q.value n ∘ x) from funext fun _ => map_neg _ _]
    exact r.test.neg_mem (hx n)

def condition : Submodule R (A → U) where
  __ := (q.accepted r).toAddSubmonoid
  smul_mem' := by
    have stable (x) (hx : x ∈ q.accepted r) : π • x ∈ q.accepted r := by
      intro n
      rw [show q.value n ∘ (π • x) = pointwise D (q.value n ∘ x) from
        funext fun g => q.step n (x g)]
      exact r.closed _ (hx n)
    exact fun c _ h => scalar_mem _ stable c h

theorem saturated : Faces.Sat π (q.condition r) := by
  intro k x hx n
  have e : q.value (n+k) ∘ (π^k • x) = q.value n ∘ x := by
    funext g
    rw [Function.comp_apply,Pi.smul_apply,q.scale,q.lower]
    rfl
  rw [← e]
  exact hx (n+k)

theorem finite (complete : q.Complete) {n : ℕ} {x : A → M}
    (hx : x ∈ r.test) (kill : ∀ g, (D^n) (x g) = 0) :
    ∃ u ∈ q.condition r, ∀ g, x g = q.value n (u g) :=
  q.lift_test complete r hx kill

end Readings
end QACorner
#print axioms QACorner.scalar_mem
#print axioms QACorner.Readings.saturated
#print axioms QACorner.Readings.finite
