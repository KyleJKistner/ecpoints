import Selmer.MixedRealization
import Selmer.SpecializedSelmer
import Selmer.DivisibleCharacterRat
/-!
# A common source with fixed residual coordinates

The differential and both parts of its contraction are chosen once.
The comparison below allows another ring and a fresh choice of
contraction. Only the ordinary global residual basis is fixed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.MixedModel.Data
open ContinuousFibre Primitive ResidualRows Boundary Bar Subcomplex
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
  (D : MixedModel.Data red charts)


open Matrix Comparison

variable [Fintype ι] [DecidableEq ι] (b : Basis ι k (GlobalSelmer G))

open Duality Normalize

variable {D b} {M : Matrix ι ι E}
theorem Realizes.basic (src : D.Realizes b M) :
    Mᴴ = -M ∧ M.map (Ideal.Quotient.mk (RingHom.ker red.ρ)) = 0 := by
  obtain ⟨_,_,m,_⟩ := src
  exact ⟨m.skew,m.minimal⟩

variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
  {L' : Γ →* Module.End R U} {H : Diagram A L' N O}
  {φ : E →+* R} {r : V →+ U}

theorem Realizes.selmer (src : D.Realizes b M) (C : FibreQuotient.Data F H φ r)
    (loc : FibreSubgroup.Local H) :
    Nonempty (Duality.Kernel (M.map φ) ≃ₗ[R] FibreSubgroup.Sel H) := by
  obtain ⟨_,T,_⟩ := src
  exact ⟨C.selmer T.low loc⟩

variable [StarRing R] {J Y : Type*} [CommRing J] [StarRing J]
  [AddCommGroup Y] [Module J Y] {Linf : Γ →* Module.End J Y} {fJ : J →+* R}
  {π : J} {a : ℕ} {s : R}

/-- The chosen matrix works for any quotient diagram satisfying the
finite Kummer conditions. The character is constructed internally on
the finite ring from a single nonzero element in every nonzero ideal. -/
theorem Realizes.dual (src : D.Realizes b M) (C : FibreQuotient.Data F H φ r)
    (loc : FibreSubgroup.Local H) (X : GlobalTorsion.Sequence fJ (π ^ a) L' Linf)
    (P : ∀ v, Submodule J (FibreSubgroup.H1 (Linf.comp (A.loc v)) (O v)))
    (act : GlobalTorsion.Orbits Linf N) (fixed : ∀ y, (∀ γ, Linf γ y = y) → y = 0)
    (pre : X.Preimage H P) (starφ : ∀ t, φ (star t) = star (φ t))
    (starf : ∀ t, fJ (star t) = star (fJ t)) (hπ : Associated (star π) π)
    (ne : s ≠ 0) (soc : ∀ x : R, x ≠ 0 → x ∣ s) :
    letI : Module J (Coker (M.map φ)) := Module.compHom (Coker (M.map φ)) fJ
    Nonempty (Coker (M.map φ) ≃ₗ[J] ModScalar
        (StarDual (GlobalTorsion.Infinite H Linf P) RatModInt) (π ^ a)) := by
  letI : Finite R := Finite.of_surjective φ C.ring_surjective
  obtain ⟨_,T,m,_⟩ := src
  obtain ⟨_,detect⟩ := RatModInt.exists_detects ne soc
  exact ⟨C.dual T.low loc X P act fixed pre m.skew starφ starf detect
    RatModInt.torsionBound hπ (RatModInt.extends_group _)⟩

end Selmer.MixedModel.Data
#print axioms Selmer.MixedModel.Data.Realizes.basic
#print axioms Selmer.MixedModel.Data.Realizes.selmer
#print axioms Selmer.MixedModel.Data.Realizes.dual
