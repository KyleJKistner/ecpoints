import Selmer.GeoLimit
import Selmer.GeoDecompose
import Selmer.GeoColumns

/-!
# Two-term Kummer complexes from point data

The only generation input is finiteness of the rational points modulo the
first isogeny. The integral presentation, minimality, generators, lifts,
finite-level cochain bases and local comparisons are all constructed.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Tower.Points
open Filter Primitive Bar ContinuousFibre FibreSubgroup KummerControl ResidualRows

universe uA uT uR

variable {G D S V : Type*} {A : Type uA} {R : Type uR} {T : Type uT}
  [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  [CommRing S] [AddCommGroup V] [Module S V]
  {π : R} {M : G →* AddMonoid.End A} {L : G →* Module.End R T}
  {N : G → Filter G} {J : G →* Module.End R D}
  {W : Tower π L N M} {E : Embedding J M} (P : W.Points E)

/-- The two index sets parameterize the torsion and free summands. -/
structure Decomposition where
  I : Type
  U : Type
  [finiteI : Fintype I]
  [finiteU : Fintype U]
  n : I → ℕ
  e : P.subgroup ≃ₗ[R] Diagonal.group π n U
  regular : Function.Injective (fun r : R => π • r)

attribute [instance] Decomposition.finiteI Decomposition.finiteU

theorem exists_decomposition [Finite (W.quotient 1)] (complete : Complete π)
    (uniformizer : Uniformizer π) : Nonempty P.Decomposition := by
  obtain ⟨_,f,hf⟩ := P.generators complete
  obtain ⟨I,U,hi,hu,n,⟨e⟩⟩ := uniformizer.decompose f hf
  exact ⟨⟨I,U,n,e,uniformizer.regular⟩⟩

/-- Choose once, before any finite level or residual comparison. -/
def decomposition [Finite (W.quotient 1)] (complete : Complete π)
    (uniformizer : Uniformizer π) : P.Decomposition :=
  (P.exists_decomposition complete uniformizer).some

namespace Decomposition

variable {P} (C : P.Decomposition)
  {L' : G →* Module.End S V} {m : ℕ} {f : R →+* S}
  (Q : Level π m L L') (X : GlobalTorsion.Sequence f (π ^ m) L' J)
  (identify : ∀ t, W.t m t = E.i (X.i (Q.p t)))

abbrev relation := Diagonal.presentation C.n C.e (W.saturated P.digits P.compat)
abbrev lifts := P.diagonal C.n C.e
abbrev positive := C.lifts.positive Q

theorem minimal : C.relation.Minimal :=
  Diagonal.minimal C.n C.e (W.saturated P.digits P.compat) C.regular

include identify in
def model : Model X (C.positive Q) P.infinite :=
  P.modelOfLift Q X identify C.lifts

include identify in
theorem certified :
    Certified.{_,_,_,_,_,uA,uT,uR,uR} X (C.positive Q) P.infinite :=
  P.certifiedDiagonal Q X identify C.n C.e

include identify in
theorem control : AtPlace (C.positive Q) ∧
    ∀ x, x ∈ LinearMap.range (positiveMap (C.positive Q)) ↔ X.mapH N x ∈ P.infinite :=
  comparisons _ _ _ (C.certified Q X identify)

def source : Basis C.I R (C.I → R) := by classical exact Pi.basisFun R C.I

def target : Basis (C.U ⊕ C.I) R ((C.U → R) × (C.I → R)) := by
  classical
  exact (Pi.basisFun R C.U).prod (Pi.basisFun R C.I)

variable (kill : Q.ρ (π ^ m) = 0)

def basisZero : Basis C.I S (C.positive Q).u0 :=
  C.lifts.basisZero C.minimal Q kill C.source

def basisOne : Basis (C.U ⊕ C.I) S (C.positive Q).u1 :=
  C.lifts.basisOne C.minimal Q kill C.target

theorem basisZero_apply (i : C.I) :
    (C.basisZero Q kill i).val = Q.p (C.lifts.a (C.source i)) :=
  C.lifts.basisZero_apply C.minimal Q kill C.source i

theorem basisOne_apply (i : C.U ⊕ C.I) (g : G) :
    (C.basisOne Q kill i).val g = Q.p ((C.lifts.b (C.target i)).val g) :=
  C.lifts.basisOne_apply C.minimal Q kill C.target i g

include kill in
theorem terms : (C.positive Q).Terms := C.lifts.terms C.minimal Q kill C.source C.target

include kill in
theorem splitTerms [Finite S] [Module.Free S V] [Module.Finite S V]
    {k : Type*} [Field k] {n : ℕ} (ρ : S →+* k) (onto : Function.Surjective ρ)
    (nil : RingHom.ker ρ ^ n = ⊥) : PositiveQuotient.SplitTerms (C.positive Q) :=
  C.lifts.splitTerms C.minimal Q kill ρ onto nil C.source C.target

section Residue
variable {k B : Type*} [Field k] [AddCommGroup B] [Module k B]
  {L₀ : G →* Module.End k B} (q : Level π 1 L L₀) (kill₀ : q.ρ π = 0)

include kill₀ in
theorem fixedRank : Module.finrank k (LinearMap.ker (FibreSubgroup.principal L₀)) =
    Fintype.card C.I := C.lifts.fixed_rank C.minimal q kill₀ C.source

include kill₀ in
theorem positiveRank :
    Module.finrank k (placeImage L₀ N (C.positive q).u1) = Fintype.card C.U + Fintype.card C.I :=
  (C.lifts.positive_rank C.minimal q kill₀ C.target).trans Fintype.card_sum

include kill₀ in
theorem dimension (euler : Module.finrank k (PlaceH1 L₀ N) =
      2 * Module.finrank k (LinearMap.ker (FibreSubgroup.principal L₀)) +
      2 * Fintype.card C.U) :
    Module.finrank k (PlaceH1 L₀ N) =
      2 * Module.finrank k (placeImage L₀ N (C.positive q).u1) :=
  Diagonal.dimension C.n C.e (W.saturated P.digits P.compat)
    P.lattice C.regular q kill₀ euler

end Residue
end Decomposition
end Selmer.KummerPreimage.Tower.Points

#print axioms Selmer.KummerPreimage.Tower.Points.decomposition
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.certified
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.control
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.basisZero_apply
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.basisOne_apply
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.terms
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.splitTerms
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.dimension
