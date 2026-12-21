import Selmer.AllPlacesDual
import Selmer.DivisibleCharacterPrimary
import Selmer.MixedRigidity

/-!
# One mixed-characteristic presentation for all admissible evaluations

The integral input consists of ordinary scalar invariants, local charts,
the representation and field duality. Each evaluation specifies cochain
data, its torsion sequence and local conditions. It contains neither a
matrix nor a comparison of global cohomology groups.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer
open ContinuousFibre Boundary Duality Normalize Matrix

variable {B V Γ S : Type*} [CommRing B] [StarRing B] [AddCommGroup V] [Module B V]
  [Group Γ] {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End B V}

/-- Local and coefficient data for one specialization. The full group is
introduced separately to keep the unramified conditions explicit. -/
structure Twist (F : Diagram A L N O) (R U J Y : Type*) [CommRing R] [StarRing R]
    [AddCommGroup U] [Module R U] [CommRing J] [StarRing J] [AddCommGroup Y] [Module J Y]
    (π : J) (a : ℕ) (fJ : J →+* R) where
  eval : B →+* R
  respects : ∀ z, eval (star z) = star (eval z)
  finiteAction : Γ →* Module.End R U
  finiteFibre : Diagram A finiteAction N O
  coeff : V →+ U
  change : FibreQuotient.Data F finiteFibre eval coeff
  comparison : FibreSubgroup.Local finiteFibre
  action : Γ →* Module.End J Y
  seq : GlobalTorsion.Sequence fJ (π ^ a) finiteAction action
  orbits : GlobalTorsion.Orbits action N
  fixed : ∀ x, (∀ g, action g x = x) → x = 0
  places : ∀ v, Submodule J (FibreSubgroup.H1 (action.comp (A.loc v)) (O v))
  preimage : seq.Preimage finiteFibre places

end Selmer

namespace Selmer.MixedTrace.Data
open ContinuousFibre Boundary Duality Normalize Matrix ResidualRows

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


variable {ι R J Λ Z : Type*} [Fintype ι] [DecidableEq ι]
  [CommRing R] [StarRing R]
  [CommRing J] [StarRing J]
  {π : J} {fJ : J →+* R}
  [Group Λ] {q : Λ →* Γ} {M : Λ → Filter Λ} {I : Z → Subgroup Λ}
  (b : Basis ι k (GlobalSelmer G))

set_option maxHeartbeats 1000000 in
/-- The same matrix works in every member of the family. H¹ is taken
inside ordinary continuous global cohomology. The dual on the right of
the H² assertion includes the unramified conditions at omitted places. -/
theorem common_matrix [TrivialStar k] [Module.Free B V] [Module.Finite B V]
    (cover : AllPlaces.Cover q N M I) (sites : AllPlaces.Retained A O q M)
    (ℓ : ℕ) (chain : ∀ x y : R, x ∣ y ∨ y ∣ x) (hp : ¬ IsUnit (ℓ : R))
    (starf : ∀ t, fJ (star t) = star (fJ t)) (hπ : Associated (star π) π) (a : ℕ)
    (U Y : Type*) [AddCommGroup U] [Module R U] [AddCommGroup Y] [Module J Y] :
    ∃ D₀ : Matrix ι ι B, D.model.Realizes b D₀ ∧
      D₀ᴴ = -D₀ ∧ D₀.map (Ideal.Quotient.mk (RingHom.ker red.ρ)) = 0 ∧
      ∀ e : Twist F R U J Y π a fJ,
        Nonempty (Duality.Kernel (D₀.map e.eval) ≃ₗ[R] FibreSubgroup.Sel e.finiteFibre) ∧
        (letI : Module J (Coker (D₀.map e.eval)) := Module.compHom (Coker (D₀.map e.eval)) fJ
         Nonempty (Coker (D₀.map e.eval) ≃ₗ[J] ModScalar
            (StarDual (sites.subgroup e.action I e.places) (Pruefer ℓ)) (π ^ a))) := by
  obtain ⟨D₀,src⟩ := D.model.exists_realization b
  refine ⟨D₀,src,src.basic.1,src.basic.2,fun e => ⟨src.selmer e.change e.comparison,?_⟩⟩
  letI : Finite R := Finite.of_surjective e.eval e.change.ring_surjective
  obtain ⟨_,contraction,model,_⟩ := src
  obtain ⟨_,detect⟩ := Pruefer.exists_detects_of_chain ℓ chain hp
  letI : Module J (Coker (D₀.map e.eval)) := Module.compHom (Coker (D₀.map e.eval)) fJ
  exact ⟨(e.change.dual contraction.low e.comparison e.seq e.places e.orbits e.fixed e.preimage
    model.skew e.respects starf detect (Pruefer.torsionBound ℓ) hπ
    (Pruefer.extends_group ℓ _)).trans
    (cover.dual e.finiteFibre sites e.action e.places (Pruefer ℓ) (π ^ a))⟩

end Input
end Selmer.MixedTrace.Data

#print axioms Selmer.MixedTrace.Data.Input.common_matrix
