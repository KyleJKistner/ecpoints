import Selmer.FibreKernel
import Selmer.GlobalTorsion

/-!
# The dual Selmer quotient presented by a specialized matrix

Start from one contraction over B. Specializing the cochains along φ and
then including the finite coefficients into the divisible module identifies
the matrix kernel with the π^a-torsion of the infinite Selmer group. The
skew-Hermitian matrix pairing and character extension give the corresponding
cokernel description over R.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.FibreQuotient.Data
open Boundary ContinuousFibre Matrix Normalize Duality

variable {B S V W Γ ι : Type*} [CommRing B] [CommRing S]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module S W]
  [Group Γ] {L : Γ →* Module.End B V} {L' : Γ →* Module.End S W}
  {N : Γ → Filter Γ} {A : Sites Γ ι} {O : ∀ v, A.D v → Filter (A.D v)}
  {F : Diagram A L N O} {G : Diagram A L' N O}
  {φ : B →+* S} {p : V →+ W} (D : Data F G φ p)
  [Finite B] {J C : Type*} [Fintype J] [AddCommGroup C] [Module B C]
  {g : F.Y →ₗ[B] C} {M : Matrix J J B}
  (T : Reduction.Contraction F.differential₀ F.differential₁ g (Reduction.action M))
  (loc : FibreSubgroup.Local G)
  {R Y : Type*} [CommRing R] [AddCommGroup Y] [Module R Y]
  {H : Γ →* Module.End R Y} {f : R →+* S} {π : R} {a : ℕ}
  (X : GlobalTorsion.Sequence f (π ^ a) L' H)
  (P : ∀ v, Submodule R (FibreSubgroup.H1 (H.comp (A.loc v)) (O v)))
  (act : GlobalTorsion.Orbits H N) (fixed : ∀ y, (∀ γ, H γ y = y) → y = 0)
  (pre : X.Preimage G P)

/-- Kernel control constructed from the source contraction and the
coefficient inclusion. -/
def torsionEquiv :
    Kernel (M.map φ) ≃+ Torsion (GlobalTorsion.Infinite G H P) (π ^ a) :=
  (D.selmer T loc).toAddEquiv.trans (X.selEquiv G P act fixed pre)

theorem torsionEquiv_smul (t : R) (x : Kernel (M.map φ)) :
    D.torsionEquiv T loc X P act fixed pre (f t • x) =
      t • D.torsionEquiv T loc X P act fixed pre x := by
  change X.selEquiv G P act fixed pre (D.selmer T loc (f t • x)) =
    t • X.selEquiv G P act fixed pre (D.selmer T loc x)
  rw [map_smul,X.selEquiv_smul]

variable [StarRing B] [StarRing S] [StarRing R] {U : Type*} [AddCommGroup U]

/-- The cokernel after specialization is the quotient of the contragredient
character module of the infinite Selmer group by π^a. Finiteness of the
specialized ring follows from the coefficient quotient. -/
def dual (skew : Mᴴ = -M) (starφ : ∀ b, φ (star b) = star (φ b))
    (starf : ∀ t, f (star t) = star (f t)) {χ : S →+ U}
    (hχ : Detects χ) (hU : TorsionBound U) (hπ : Associated (star π) π)
    (he : Extends (GlobalTorsion.Infinite G H P) U) :
    letI : Module R (Coker (M.map φ)) := Module.compHom (Coker (M.map φ)) f
    Coker (M.map φ) ≃ₗ[R] ModScalar (StarDual (GlobalTorsion.Infinite G H P) U) (π ^ a) := by
  letI : Finite S := Finite.of_surjective φ D.ring_surjective
  exact specialization_map skew φ starφ f starf hχ hU hπ a he
    (D.torsionEquiv T loc X P act fixed pre)
    (D.torsionEquiv_smul T loc X P act fixed pre)

end Selmer.FibreQuotient.Data

#print axioms Selmer.FibreQuotient.Data.torsionEquiv
#print axioms Selmer.FibreQuotient.Data.torsionEquiv_smul
#print axioms Selmer.FibreQuotient.Data.dual
