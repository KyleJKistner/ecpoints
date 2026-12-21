import Selmer.TowerBaseline
import Selmer.BaselineFamily

/-!
# Simultaneous finite and divisible control from geometric points
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Boundary ContinuousFibre ResidualRows Normalize Duality Matrix

variable {R k Γ S W I ι d Λ Z : Type*} {J U E : Type}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [Finite W] [Nontrivial W] [Group Γ] [Fintype S] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  [CommRing J] [StarRing J] [AddCommGroup U] [Module J U] [AddCommGroup E] [Group Λ]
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
  {π : J} 
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ} {u : J} {m : ℕ}

  {Jact : Γ →* Module.End J U} {geom : Γ →* AddMonoid.End E}
  {Z₀ : KummerPreimage.Tower π Jact N geom}
  (c : Z₀.Compatible) (B : KummerControl.Level π m Jact (specialized a ν 1))
  (B₀ : KummerControl.Level π 1 Jact L₀)
  {digits : KummerPreimage.Digits π} {hm : 0 < m}

set_option maxHeartbeats 3500000 in
theorem geometric_family
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι p) ρ)
    (hp : Irreducible p) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, B.ρ (star t) = star (B.ρ t))
    (root : u ^ p = 1) (unitary : u * star u = 1) (diff : u - 1 = π)
    (P : GeometricPlaces c B B₀ Q digits hm) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι p)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      ∀ e : ι → Fin p,
        (∀ i : ι, specialize (reduced_root B.ρ root) e (generator R p i) = B.ρ u ^ (e i).val) ∧
        ρ.comp (specialize (reduced_root B.ρ root) e) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize (reduced_root B.ρ root) e)) ≃ₗ[R] FibreSubgroup.Sel (Q.fibre (character (reduced_root B.ρ root) e))) ∧
        (letI : Module J (Coker (Δ.map (specialize (reduced_root B.ρ root) e))) :=
            Module.compHom (Coker (Δ.map (specialize (reduced_root B.ρ root) e))) B.ρ
         Nonempty (Coker (Δ.map (specialize (reduced_root B.ρ root) e)) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup ((geometricLayers c B B₀).twisted (character root e)) inertia ((P.baseline c B B₀ charts).places (character root e))) (Pruefer p)) (π ^ m))) := by
  exact baseline_family D b cover sites ρ res hp hc chain starf root unitary diff
    (P.baseline c B B₀ charts)

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.geometric_family
