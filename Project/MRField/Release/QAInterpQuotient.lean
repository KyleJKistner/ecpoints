import MRField.Release.QAInterpDigits

/-! Quotients of a transported lattice. Both the residual module and
the upper module retain the Galois actions induced on representatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace QAInterp
open MRChecks.Power
open scoped Classical

variable {R G P : Type} [CommRing R] [Group G] [AddCommGroup P] [Module R P]
    (π : R) (n : ℕ) (ρ : G →* Module.End R P)

def quotientRep : G →* Module.End R (Dig π n P) where
  toFun g := (multiples π n P).mapQ (multiples π n P) (ρ g)
    (fun _ hx => map_digits (ρ g) hx)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply,map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply,map_mul,Module.End.mul_apply,Module.End.mul_apply,
      Submodule.mapQ_apply,Submodule.mapQ_apply]

abbrev quotientAction : DistribMulAction G (Dig π n P) :=
  DistribMulAction.compHom _ (quotientRep π n ρ)

theorem quotientAction_mk (g : G) (x : P) :
    letI := quotientAction π n ρ
    g • (Submodule.Quotient.mk x : Dig π n P) = Submodule.Quotient.mk ((ρ g) x) :=
  rfl

theorem killed_digit (x : Dig π 1 P) : π • x = 0 := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y,by rw [pow_one]⟩

theorem killed_quotient (x : P) (hx : x ∈ multiples π n P) :
    (multiples π n P).mkQ x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr hx

end QAInterp
#print axioms QAInterp.quotientRep
#print axioms QAInterp.quotientAction_mk
#print axioms QAInterp.killed_digit
#print axioms QAInterp.killed_quotient
