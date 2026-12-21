import Selmer.SwitchKummer

/-!
# A matrix at every switch vector from local data

The evaluated quotient action and the three positive cochain images are
fixed before passing to cohomology. No finite-to-infinite local preimage
hypothesis is imposed. The trace and scalar character comparisons are
constructed in the preceding modules.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Boundary ContinuousFibre ResidualRows Normalize Duality Matrix

variable {R k Γ S W I ι d J Y Λ Z : Type*}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [Group Γ] [Fintype S] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  [CommRing J] [StarRing J] [AddCommGroup Y] [Module J Y] [Group Λ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p : ℕ} [NeZero p] {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι p}
  {F : Diagram A (universal a ν) N O} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches ι p)) (I → GroupRing R (Switches ι p))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches ι p)}
  {χ₀ : Γ →* k} {redV : (I → GroupRing R (Switches ι p)) →+ W}
  {n : ℕ} {ω : Γ →* ZMod n} {hn : 0 < n}
  {T : MixedTrace.Data A ω N O} {φ : ZMod n →+* GroupRing R (Switches ι p)}
  {red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀}
  {charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  {π : J} {fJ : J →+* R}
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ} {ζ : R}

set_option maxHeartbeats 2200000 in
/-- The matrix is simultaneous in all vectors, including the zero vector.
The input family K is required at every vector. -/
theorem integral_family
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι p) ρ)
    (hp : Irreducible p) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, fJ (star t) = star (fJ t)) (hπ : Associated (star π) π) (m : ℕ)
    (root : ζ ^ p = 1) (unitary : ζ * star ζ = 1)
    (split : ∀ v, PositiveQuotient.SplitTerms (F.pos v))
    (K : ∀ e : ι → Fin p, Integral a ν (character root e) F L₀ π m fJ Y) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι p)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      ∀ e : ι → Fin p,
        (∀ i : ι, specialize root e (generator R p i) = ζ ^ (e i).val) ∧
        ρ.comp (specialize root e) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize root e)) ≃ₗ[R] FibreSubgroup.Sel (K e).fibre) ∧
        (letI : Module J (Coker (Δ.map (specialize root e))) :=
            Module.compHom (Coker (Δ.map (specialize root e))) fJ
         Nonempty (Coker (Δ.map (specialize root e)) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup (K e).action inertia (K e).places) (Pruefer p)) (π ^ m))) := by
  exact all_vectors D b cover sites ρ res hp hc chain starf hπ m root unitary
    (fun e => (K e).atCharacter split D.fixed)

set_option maxHeartbeats 2200000 in
/-- This form asks for local data only for the chosen vectors. -/
theorem family {Ω : Type*} (label : Ω → ι → Fin p)
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι p) ρ)
    (hp : Irreducible p) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, fJ (star t) = star (fJ t)) (hπ : Associated (star π) π) (m : ℕ)
    (root : ζ ^ p = 1) (unitary : ζ * star ζ = 1)
    (split : ∀ v, PositiveQuotient.SplitTerms (F.pos v))
    (K : ∀ e : Ω, Integral a ν (character root (label e)) F L₀ π m fJ Y) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι p)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      ∀ e : Ω,
        (∀ i : ι, specialize root (label e) (generator R p i) = ζ ^ (label e i).val) ∧
        ρ.comp (specialize root (label e)) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize root (label e))) ≃ₗ[R] FibreSubgroup.Sel (K e).fibre) ∧
        (letI : Module J (Coker (Δ.map (specialize root (label e)))) :=
            Module.compHom (Coker (Δ.map (specialize root (label e)))) fJ
         Nonempty (Coker (Δ.map (specialize root (label e))) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup (K e).action inertia (K e).places) (Pruefer p)) (π ^ m))) := by

  have nu : ¬ IsUnit (p : R) := by
    intro u
    have z := u.map ρ
    rw [map_natCast,hc] at z
    exact not_isUnit_zero z
  obtain ⟨Δ,src,sk,minimal,all⟩ :=
    D.common_matrix b cover sites p chain nu starf hπ m (I → R) Y
  refine ⟨Δ,src,sk,?_,fun e => ⟨specialize_generator root (label e),
    (specialize_comp root (label e) hp hc).trans res.symm,?_⟩⟩
  · exact Matrix.ext fun i j => RingHom.mem_ker.mp (zero_mod_iff.mp minimal i j)
  · exact all (asTwist a ν _ F (specialize_star root (label e) unitary)
      ((K e).atCharacter split D.fixed))

def bitVector (p : ℕ) [NeZero p] (e : ι → Bool) : ι → Fin p :=
  fun i => if e i then 1 else 0

set_option maxHeartbeats 2200000 in
/-- This form asks for local data only for the binary vectors used in the switch argument. -/
theorem binary_family
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι p) ρ)
    (hp : Irreducible p) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, fJ (star t) = star (fJ t)) (hπ : Associated (star π) π) (m : ℕ)
    (root : ζ ^ p = 1) (unitary : ζ * star ζ = 1)
    (split : ∀ v, PositiveQuotient.SplitTerms (F.pos v))
    (K : ∀ e : ι → Bool, Integral a ν (character root (bitVector p e)) F L₀ π m fJ Y) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι p)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      ∀ e : ι → Bool,
        (∀ i : ι, specialize root (bitVector p e) (generator R p i) = ζ ^ (bitVector p e i).val) ∧
        ρ.comp (specialize root (bitVector p e)) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize root (bitVector p e))) ≃ₗ[R] FibreSubgroup.Sel (K e).fibre) ∧
        (letI : Module J (Coker (Δ.map (specialize root (bitVector p e)))) :=
            Module.compHom (Coker (Δ.map (specialize root (bitVector p e)))) fJ
         Nonempty (Coker (Δ.map (specialize root (bitVector p e))) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup (K e).action inertia (K e).places) (Pruefer p)) (π ^ m))) := by

  exact family (bitVector p) D b cover sites ρ res hp hc chain starf hπ m root unitary split K

end Selmer.SwitchRing
#print axioms Selmer.SwitchRing.integral_family
#print axioms Selmer.SwitchRing.family
#print axioms Selmer.SwitchRing.binary_family
