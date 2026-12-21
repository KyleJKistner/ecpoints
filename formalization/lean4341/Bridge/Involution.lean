import Bridge.Completion

/-!
# Extending a conjugation that preserves the completion ideal
-/
noncomputable section
set_option autoImplicit false
namespace ECPoints.Coef
open Ideal AdicCompletion

variable {R : Type*} [CommRing R] (M : Ideal R)
  (e : R ≃+* R) (stable : M = Ideal.map e M) (inv : Function.Involutive e)

theorem factor_eval {m n : ℕ} (h : m ≤ n) (x : AdicCompletion M R) :
    Ideal.Quotient.factorPow M h (evalₐ M n x) = evalₐ M m x := by
  obtain ⟨f,rfl⟩ := AdicCompletion.mk_surjective M R x
  rw [evalₐ_mk,evalₐ_mk]
  have eq := AdicCauchySequence.mk_eq_mk h f
  apply congrArg (Ideal.Quotient.factor (show M ^ m • ⊤ ≤ M ^ m by simp)) at eq
  exact eq

def aut (n : ℕ) : (R ⧸ M ^ n) ≃+* (R ⧸ M ^ n) :=
  Ideal.quotientEquiv _ _ e (by rw [Ideal.map_pow]; exact congrArg (· ^ n) stable)

theorem aut_mk (n : ℕ) (x : R) :
    aut M e stable n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (e x) := rfl

theorem aut_factor {m n : ℕ} (h : m ≤ n) (x : R ⧸ M ^ n) :
    Ideal.Quotient.factorPow M h (aut M e stable n x) =
      aut M e stable m (Ideal.Quotient.factorPow M h x) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

def line (n : ℕ) : AdicCompletion M R →+* R ⧸ M ^ n :=
  (aut M e stable n).toRingHom.comp (evalₐ M n).toRingHom

theorem compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow M h).comp (line M e stable n) = line M e stable m := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factorPow M h (aut M e stable n (evalₐ M n x)) =
    aut M e stable m (evalₐ M m x)
  rw [aut_factor,factor_eval]

def extend : AdicCompletion M R →+* AdicCompletion M R :=
  AdicCompletion.liftRingHom M (line M e stable) (compatible M e stable)

theorem extend_eq (n : ℕ) (x : AdicCompletion M R) :
    evalₐ M n (extend M e stable x) = aut M e stable n (evalₐ M n x) :=
  AdicCompletion.evalₐ_liftRingHom M (line M e stable) (compatible M e stable) n x

theorem extend_of (x : R) :
    extend M e stable (algebraMap R (AdicCompletion M R) x) =
      algebraMap R (AdicCompletion M R) (e x) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  change evalₐ M n (extend M e stable (of M R x)) = evalₐ M n (of M R (e x))
  rw [extend_eq,evalₐ_of,evalₐ_of,aut_mk]

include inv in
theorem involutive : Function.Involutive (extend M e stable) := by
  intro x
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [extend_eq,extend_eq]
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (evalₐ M n x)
  rw [← hy,aut_mk,aut_mk,inv y]

abbrev conjugation (h : Function.Involutive e) : StarRing (AdicCompletion M R) where
  star := extend M e stable
  star_involutive := involutive M e stable h
  star_mul x y := (map_mul (extend M e stable) x y).trans (mul_comm _ _)
  star_add := map_add _

end ECPoints.Coef
#print axioms ECPoints.Coef.conjugation
