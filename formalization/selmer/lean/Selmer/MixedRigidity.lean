import Selmer.MixedStep
import Selmer.MixedTraceModel
import Selmer.CommonPresentation

/-!
# Exact paired compatibility of independently chosen realizations

One integral normalization on ordinary scalar cycles suffices. The target
may have its own normalized presentation. The coefficient change need
not be a quotient. A single residual global basis is fixed throughout.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedTrace.Data
open ContinuousFibre ResidualRows Boundary Matrix
variable {B k V W Γ S : Type*} [CommRing B] [StarRing B] [Finite B]
  [Field k] [StarRing k] [Finite k] [AddCommGroup V] [Module B V]
  [AddCommGroup W] [Module k W] [Group Γ] [Fintype S]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End B V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form B V} {f₀ : Translation.Form k W}
  {χ : Γ →* B} {χ₀ : Γ →* k} {p : V →+ W}
  {n : ℕ} {ω : Γ →* ZMod n}

namespace Input
variable {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  {T : Data A ω N O} {hn : 0 < n} {φ : ZMod n →+* B}
  (D : T.Input hn φ red charts)

variable {C U : Type*} [CommRing C] [StarRing C] [Finite C]
  [AddCommGroup U] [Module C U] {L' : Γ →* Module.End C U}
  {H : Diagram A L' N O} {f' : Translation.Form C U} {χ' : Γ →* C} {q : U →+ W}
  {red' : Chart.Transition q f' χ' f₀ χ₀ L' L₀}
  {charts' : Chart.Family q (RingHom.ker red'.ρ) f' χ' f₀ χ₀ H G}
  {ψ : ZMod n →+* C} (D' : T.Input hn ψ red' charts')


variable {D D'} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {b : Basis ι k (GlobalSelmer G)} {M : Matrix ι ι B} {M' : Matrix ι ι C}
  {π : B →+* C} {r : V →+ U}
  (src : D.model.Realizes b M) (dst : D'.model.Realizes b M')
  (P : FibreMorphism.Data F H π r)
  (scalar : ∀ z, red'.ρ (π z) = red.ρ z) (sq : ∀ v, q (r v) = p v)

include src dst P scalar sq

theorem step : Transfer.Step (RingHom.ker red'.ρ) (M.map π) M' :=
  src.step_of_cups dst P scalar sq (fun x y _ _ => D.cup_agreement D' P sq x y)

theorem congruence (hs : ∀ z, π (star z) = star (π z)) :
    ∃ V : Matrix ι ι C, IsUnit V ∧ V.map (Ideal.Quotient.mk (RingHom.ker red'.ρ)) = 1 ∧
      Vᴴ * M' * V = M.map π := by
  have skew : (M.map π)ᴴ = -(M.map π) := by
    rw [← Matrix.conjTranspose_map _ hs,src.basic.1]
    exact Matrix.ext fun i j => map_neg π (M i j)
  refine PairedRigidity.congruence D'.model.half_spec D'.nil.choose_spec
    ?_ skew dst.basic.1 (.rel _ _ (step src dst P scalar sq))
  intro x hx
  exact RingHom.mem_ker.mpr ((D'.fix x).trans hx)

theorem leading {j : ℕ}
    (low : (M.map π).map (Ideal.Quotient.mk ((RingHom.ker red'.ρ)^j)) = 0) :
    M'.map (Ideal.Quotient.mk ((RingHom.ker red'.ρ)^(j+1))) =
      (M.map π).map (Ideal.Quotient.mk ((RingHom.ker red'.ρ)^(j+1))) := by
  obtain ⟨_,_,c,e,f⟩ := step src dst P scalar sq
  exact Normalize.leading_eq c e f low

end Input
end Selmer.MixedTrace.Data

#print axioms Selmer.MixedModel.Data.Realizes.step_of_cups
#print axioms Selmer.MixedTrace.Data.Input.step
#print axioms Selmer.MixedTrace.Data.Input.congruence
#print axioms Selmer.MixedTrace.Data.Input.leading
