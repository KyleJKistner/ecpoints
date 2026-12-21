import Bridge.PrimeColumnBase
import Selmer.MixedRealization

/-!
# Recovering the same residual basis from a specialized matrix
-/

set_option autoImplicit false
open Module (Basis)
noncomputable section
namespace ECPoints.Global.Prime.Excision.Specialize
open Selmer ContinuousFibre Primitive ResidualRows Boundary Bar Subcomplex
  ResidualSplitting Reduction ScalarRealization ScalarRealization.Compact
variable {E k : Type*} [CommRing E] [Field k]
variable {V W Γ S ι : Type*} [StarRing E] [StarRing k]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module k W] [Group Γ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form E V} {f₀ : Translation.Form k W}
  {χ : Γ →* E} {χ₀ : Γ →* k} {p : V →+ W}
  [Finite E]

variable {red : Chart.Transition p f χ f₀ χ₀ L L₀}
  {charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  {D : MixedModel.Data red charts}


open Matrix Comparison

variable [Fintype ι] [DecidableEq ι] {b : Basis ι k (GlobalSelmer G)}


variable {M : Matrix ι ι E} {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  {L' : Γ →* Module.End R U} {H : Diagram A L' N O}
  {φ : E →+* R} {q : V →+ U} (P : FibreMorphism.Data F H φ q) (r : U →+ W)
  (compat : ∀ x, r (q x) = p x)

include P compat in
theorem representatives (src : D.Realizes b M) (zero : M.map φ = 0) :
    ∃ x : OldContinuous.Columns H ι, ∀ j, ∃ z : selmerCycles G,
      z.val = (fun g => r (x.global g j)) ∧ classOfGlobal G z = b j := by
  obtain ⟨_,T,_,reprs⟩ := src
  refine ⟨columns P T.low zero,?_⟩
  intro j
  obtain ⟨z,eq,hz⟩ := reprs j
  refine ⟨z,?_,hz⟩
  rw [eq]
  exact funext fun _ => (compat _).symm

end ECPoints.Global.Prime.Excision.Specialize
#print axioms ECPoints.Global.Prime.Excision.Specialize.representatives
