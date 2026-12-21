import Bridge.HaarFiniteJetOldImage
import Bridge.HaarFiniteJetOldSites

/-!
# Producing the old Frobenius candidate for an elliptic curve

Before a new prime is chosen, the old tests give a product of at most
one commutator per column. Every pair of future places representing
the two specified classes has the prescribed Hermitian target.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7400
set_option maxErrors 10

namespace ECPoints.Conductor.HaarFinite

open Selmer Boundary ContinuousFibre ResidualRows ResidualSplitting Translation
open ActionSwitch ActionSwitch.Sources ActionSwitch.Sources.Origin ProjectiveTables
open ECPoints.Curve SAV OAI.NumberTheory.RankCircuits.XL North Reef Gal
open KummerAction OldPrimes Matrix
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {d : ℕ} {R Γ Λ S W V Δ S₀ H : Type*} [Group Γ] [Group Λ] [Group Δ] [CommGroup H]
  [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
local notation "k" => ZMod p.val

variable {f : Translation.Form R W}
  {N : Λ → Filter Λ} {N₀ : Δ → Filter Δ} {A₀ : Sites Δ S₀}
  {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)} {Lold : Δ →* Module.End R W}
  {C : Diagram A₀ Lold N₀ O₀} {χ : Δ →* R}
  {A : Sites Γ S} {c : Frobenius.Cochain f Γ (Fin d)} {X : Sources (ZMod p.val) A N}
  (Y : Origin X c C χ)
  [Algebra (ZMod p.val) R] [StarRing (ZMod p.val)] [AddCommGroup V] [Module (ZMod p.val) V]
  {f₀ : Translation.Form (ZMod p.val) V} {L₀ : Λ →* Module.End (ZMod p.val) V}
  (red : JetReduction c X.π f₀ L₀) (e : V ≃ₗ[ZMod p.val] ZMod p.val × ZMod p.val)
  [Finite W] [Finite R]
  {Lbase : Δ →* Module.End (ZMod p.val) V} {C₀ : Diagram A₀ Lbase N₀ O₀}
  (base : Chart.Family red.p (RingHom.ker red.ρ.toRingHom) f χ f₀
    (red.ρ.toMonoidHom.comp χ) C C₀)
  (classes : Classes (RingHom.ker red.ρ.toRingHom) C.differential₀ C.differential₁ Y.x.linear)
  (onto : Function.Surjective Y.π) (compatible : ∀ g, L₀ g = Lbase (Y.π g))
  (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)


variable {F : Type*} [Field F] {D : Selmer.KummerAction.Roots (ZMod p.val) F}
  {L : Γ →* (F →+* F)} {old : Finset S} (P : KummerAction.Family D L A old)
  (eqχ : c.χ = D.cyclo L (algebraMap (ZMod p.val) R))

include base classes onto compatible nondeg in
theorem old_curve_candidate (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (π : GQ →* Λ) (hπ : Function.Surjective π) (b : Leaf p ≃ₗ[k] V)
    (act : ∀ g x, L₀ (π g) (b x) = b (residual E p g x))
    {I U : Type*} [Group U] {n : ℕ} [NeZero n] {ν : U →* SwitchRing.Switches I n}
    (J : JetTest (k) R (Fin d) ν) (obs : Λ →* H)
    (inertia : InertiaActions (planeAction e L₀) obs X.π c)
    (hermitian : J.Zᴴ = J.Z)
    (normal : ∀ v : old, (A.inertia v).Normal)
    (inert : ∀ v : old, ∀ g ∈ (X.source v).inertia, L₀ (X.loc v g) = 1)
    (fixed : ∀ v : old, ∀ x, L₀ (X.loc v (X.source v).fr) x = x → x = 0)
    {g : Λ} (cyclo : c.χ (X.π g) = 1) (silent : ∀ x, L₀ g x = x → x = 0)
    {H' : Type*} [CommGroup H'] (η : jointKernel (planeAction e L₀) obs →* H') :
    ∃ w : List (↥(jointKernel (planeAction e L₀) obs) × ↥(jointKernel (planeAction e L₀) obs)),
      w.length = d ∧ η (Translation.word w) = 1 ∧
      let g₁ := X.π (Translation.word w).val * X.π g
      c.Silent g₁ ∧ c.L g₁ = c.L (X.π g) ∧ c.x g₁ = c.x (X.π g) ∧
      ∀ {A' : Sites Γ S} (B : KummerAction.Places D L A' old),
        KummerAction.Residual A' old c V → MatchesOld P c.χ (X.π g) g₁ B →
        ActionSwitch.Sources.target B eqχ (Frames.two_ne hp) = J.Z := by
  obtain ⟨v, z, hz⟩ := old_unit_pair red e (J.units red.ρ) nondeg
  have surj := old_curve_image Y red e base classes onto compatible nondeg hp hi π hπ
    b act J obs inertia
  have hu := old_sites_data red J P eqχ normal inert fixed
  have hg := baseline_silent red J cyclo silent
  have sim := jointKernel_sim (planeAction e L₀) obs X.π c inertia.trivial hz
  exact baseline_translate P eqχ (Frames.two_ne hp) _ hu hg J.Z hermitian
    (X.π.comp (jointKernel (planeAction e L₀) obs).subtype)
    inertia.trivial sim η surj hz

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.old_curve_candidate
