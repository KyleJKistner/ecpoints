import MRField.Release.QAInterpTransport
import MRField.Release.QAInterpQuotient

/-! The projection and inclusion bounds give a cardinal bound for
every reduction of the target lattice, using only full trace digits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power
open scoped Classical

variable {R X V P : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X]
    {π : R} {d e : ℕ}

theorem embed_digits (f : X →ₗ[R] V) (inc : P →ₗ[R] V)
    (reg : regular π V) (inj : Function.Injective inc)
    (image : ∀ z : V, π^d • z ∈ LinearMap.range f)
    (inside : ∀ z : V, π^e • z ∈ LinearMap.range inc)
    (q : ℕ) : Nonempty (Dig π q P ↪ Dig π (d+(q+e)) X) := by
  choose lift eq using (show ∀ x : P, ∃ y : X, f y = π^d • inc x from fun x => image (inc x))
  refine ⟨⟨fun a => Submodule.Quotient.mk (lift (representative a)),?_⟩⟩
  intro a b h
  have hx := (Submodule.Quotient.eq (multiples π (d+(q+e)) X)).mp h
  have hy : representative a - representative b ∈ multiples π q P := by
    refine scaled_digits reg f inc inj inside (le_refl (d+(q+e))) hx ?_
    rw [map_sub,eq,eq,map_sub,smul_sub]
  exact (represented a).symm.trans (((Submodule.Quotient.eq _).mpr hy).trans (represented b))

namespace Transport
variable {k : Type} [Field k] [NumberField k] {A : SAV.AbVar k} {p t : ℕ}
    [hp : Fact p.Prime] {Y Z : Type} [AddCommGroup Y] [Module (Coeff.O p t) Y]
    [AddCommGroup Z] [Module (Coeff.O p t) Z]
    (T : Transport A p t Y Z)
    (image : ∀ z : Y, Coeff.pi p t ^ d • z ∈ LinearMap.range T.f)
    (inside : ∀ z : Y, Coeff.pi p t ^ e • z ∈ LinearMap.range T.inc)
include image inside

theorem target_finite (q : ℕ) : Finite (Dig (Coeff.pi p t) q Z) := by
  obtain ⟨f⟩ := embed_digits T.f T.inc T.reg T.inj image inside q
  have := finite_one A p t
  have := finite_digits (T := Trace A p t) (Coeff.pi p t) (d+(q+e))
  exact Finite.of_injective f f.injective

theorem target_bound (q : ℕ) : Nat.card (Dig (Coeff.pi p t) q Z) ≤
    Nat.card (MRField.killed p (Geom A)) ^ (d+(q+e)) := by
  obtain ⟨f⟩ := embed_digits T.f T.inc T.reg T.inj image inside q
  have := finite_one A p t
  have := finite_digits (T := Trace A p t) (Coeff.pi p t) (d+(q+e))
  exact (Nat.card_le_card_of_injective f f.injective).trans (digits_bound A p t _)

end Transport
end QAInterp
#print axioms QAInterp.embed_digits
#print axioms QAInterp.Transport.target_finite
#print axioms QAInterp.Transport.target_bound
