import Selmer.SwitchAny

/-!
# Ring and direction data for a single marked comparison

These are the coefficient-ring hypotheses of `SwitchAny`. Packaging them
separately keeps the geometric theorem independent of the implementation
of the finite polynomial quotient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5500

namespace ECPoints.Conductor.HaarFinite

open Selmer SwitchRing DualNumber TrivSqZeroExt
open scoped Selmer.Pairing

variable {k : Type} {C Γ ι d R : Type*} [Field k] [CommRing C] [Algebra k C] [Group Γ]
  {p : ℕ} [NeZero p] {ν : Γ →* Switches ι p}

structure JetTest (k : Type) (C d : Type*) [Field k] [CommRing C] [Algebra k C]
    (ν : Γ →* Switches ι p) where
  t : ι → C[ε]
  sq : ∀ i, t i ^ 2 = 0
  order : (p : C[ε]) = 0
  h : ι
  eps : t h = ε
  other : ∀ i, i ≠ h → (t i).snd = 0
  η : Γ → Fin p
  inverse : ∀ g, (ν g).toAdd h = -η g
  units : ∀ τ : C →ₐ[k] k, ∀ a, τ a ≠ 0 → IsUnit a
  degree : ℕ
  Z : Matrix d d C
  nil : ∀ τ : C →ₐ[k] k, RingHom.ker τ.toRingHom ^ (degree + 1) = ⊥
  high : ∀ τ : C →ₐ[k] k, ∀ a b, Z a b ∈ RingHom.ker τ.toRingHom ^ degree

variable [CommRing R] [Fintype ι] [DecidableEq ι]

def JetTest.Holds (J : JetTest k C d ν) (ρ : R →+* k)
    (Δ : Matrix d d (GroupRing R (Switches ι p))) : Prop :=
  Δ.map (readAt ((algebraMap C C[ε]).comp ((algebraMap k C).comp ρ)) J.t J.sq J.order) =
      Pairing.deform 0 J.Z

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.JetTest.Holds
