import Selmer.AutomaticSplit
import Selmer.BaselineControl
import Selmer.SwitchIntegral
/-!
# One matrix from one baseline

Local restrictions are supplied only at the trivial character, at
the places where the switch group acts trivially. All other comparisons
are consequences, as are projective splittings and the scalar alignment.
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
  {Q : FixedDiagram A N O a ν} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches ι p)) (I → GroupRing R (Switches ι p))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches ι p)}
  {χ₀ : Γ →* k} {redV : (I → GroupRing R (Switches ι p)) →+ W}
  {n : ℕ} {ω : Γ →* ZMod n} {hn : 0 < n}
  {T : MixedTrace.Data A ω N O} {φ : ZMod n →+* GroupRing R (Switches ι p)}
  {red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀}
  {charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ χ₀ Q.source G}
  {π : J} {fJ : J →+* R}
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ} {u : J} {m : ℕ}


omit [StarRing R] [Finite R] [StarRing J] [NeZero p] in
theorem reduced_root (f : J →+* R) (root : u ^ p = 1) : f u ^ p = 1 := by
  rw [← map_pow, root, map_one]

theorem uniformizer_associated (unitary : u * star u = 1) (diff : u - 1 = π) :
    Associated (star π) π := by
  subst π
  refine ⟨⟨-u,-star u,by simpa using unitary,by simpa [mul_comm] using unitary⟩, ?_⟩
  change star (u - 1) * -u = u - 1
  rw [star_sub,star_one,sub_mul,mul_neg,one_mul,mul_comm (star u),unitary]
  ring

set_option maxHeartbeats 3000000 in
theorem baseline_family
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι p) ρ)
    (hp : Irreducible p) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, fJ (star t) = star (fJ t))
    (root : u ^ p = 1) (unitary : u * star u = 1) (diff : u - 1 = π)
    {Y₀ : Layers a ν L₀ N π m fJ Y} (P : Baseline Q Y₀) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι p)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      ∀ e : ι → Fin p,
        (∀ i : ι, specialize (reduced_root fJ root) e (generator R p i) = fJ u ^ (e i).val) ∧
        ρ.comp (specialize (reduced_root fJ root) e) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize (reduced_root fJ root) e)) ≃ₗ[R] FibreSubgroup.Sel (Q.fibre (character (reduced_root fJ root) e))) ∧
        (letI : Module J (Coker (Δ.map (specialize (reduced_root fJ root) e))) :=
            Module.compHom (Coker (Δ.map (specialize (reduced_root fJ root) e))) fJ
         Nonempty (Coker (Δ.map (specialize (reduced_root fJ root) e)) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup (Y₀.twisted (character root e)) inertia (P.places (character root e))) (Pruefer p)) (π ^ m))) := by
  have split : ∀ v, PositiveQuotient.SplitTerms (Q.source.pos v) :=
    fun v => PositiveQuotient.split_terms red.ρ red.surj D.nil.choose_spec (charts v).terms
  have h : fJ u * star (fJ u) = 1 := by rw [← starf, ← map_mul, unitary, map_one]
  exact integral_family D b cover sites ρ res hp hc chain starf
    (uniformizer_associated unitary diff) m (reduced_root fJ root) h split
    (fun e => P.integral (character root e) (character (reduced_root fJ root) e)
      (character_lift root fJ e) (character_low root diff e))

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.baseline_family

