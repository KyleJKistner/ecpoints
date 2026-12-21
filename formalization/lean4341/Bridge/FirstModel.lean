import Bridge.NorthGeometric
import Bridge.ProcyclicSchemeCanonical
import Bridge.IntegralResidual

/-!
# Using the standard p^(k+1) coefficient ring at k = 0

Changing the index of the model keeps the ring, root and automorphism
definitionally fixed. This lets the order-p presentation work with
families indexed by the exponent k+1.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
namespace ECPoints.Coef
open Selmer

variable {p n m : ℕ} [Fact p.Prime]

def regrade (K : Model p n) (h : n = m) : Model p m where
  A := K.A
  C := { K.C with root := h ▸ K.C.root }
  primitive := h ▸ K.primitive
  complete := K.complete

theorem regrade_eq (K : Model p n) (h : n = m) :
    regrade K h = Eq.mp (congrArg (fun d => Model p d) h) K := by
  subst m
  rfl

def first (p : ℕ) [Fact p.Prime] : Model p p :=
  regrade (standard p 0) (pow_one p)

theorem first_eq (p : ℕ) [Fact p.Prime] : first p = prime p := by
  rw [first,regrade_eq]
  rfl

end ECPoints.Coef

#print axioms ECPoints.Coef.first_eq
