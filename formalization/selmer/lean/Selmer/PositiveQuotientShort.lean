import Selmer.PositiveQuotientFibre
import Selmer.MixedModelFree

/-!
# Two-term positive conditions from residual independence

The two free modules may have different ranks. In degree one the splitting
is constructed in the locally constant cochain module. This applies to the
active columns and to the columns of a free local Kummer presentation.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PositiveQuotient
open Module ContinuousFibre Primitive Bar

variable {B S k G V W D M H M' H' ι J : Type*} [CommRing B] [CommRing S] [Field k]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module S W]
  [AddCommGroup D] [Module k D] [AddCommGroup M] [Module B M] [AddCommGroup H] [Module B H]
  [AddCommGroup M'] [Module S M'] [AddCommGroup H'] [Module S H']
  {N : G → Filter G} {π : B →+* k} {n : ℕ}

/-- Restrict the ambient space while retaining the range in the original
function module, as used in the definition of Positive.short. -/
theorem split_range_inclusion {X Y : Type*} [AddCommGroup X] [Module B X]
    [AddCommGroup Y] [Module B Y] {C : Submodule B Y} (f : X →ₗ[B] Y)
    (hf : ∀ x, f x ∈ C) (s : Split (f.codRestrict C hf)) :
    Split (Submodule.inclusion (show LinearMap.range f ≤ C by
      rintro _ ⟨x,rfl⟩
      exact hf x)) := by
  obtain ⟨r,hr⟩ := s
  refine ⟨f.rangeRestrict ∘ₗ r,LinearMap.ext ?_⟩
  rintro ⟨_,x,rfl⟩
  exact Subtype.ext (congrArg f (LinearMap.congr_fun hr x))

theorem split_one [Finite B] [Module.Free B V] [Module.Finite B V]
    (onto : Function.Surjective π) (nil : RingHom.ker π ^ n = ⊥)
    (p : V →+ D) (smul : ∀ a v, p (a • v) = π a • p v)
    (b : Basis J B H) (f : H →ₗ[B] (G → V)) (lc : ∀ x, LC₁ N (f x))
    (ind : LinearIndependent k (fun i g => p (f (b i) g))) :
    Split (f.codRestrict (c1 B V N) lc) := by
  letI : Module.Projective B (c1 B V N) := MixedModel.c1_projective π onto nil N
  let red : c1 B V N →+ (G → D) := (p.compLeft G).comp (c1 B V N).subtype.toAddMonoidHom
  exact split_of_independent onto nil red (fun r x => funext fun g => smul r (x.val g))
    b _ ind

variable [Group G] {L : G →* Module.End B V} {L' : G →* Module.End S W}
  [Finite B] [Module.Free B V] [Module.Finite B V]
  (res : Function.Surjective π) (nil : RingHom.ker π ^ n = ⊥)
  (p : V →+ D) (ps : ∀ a v, p (a • v) = π a • p v)
  (e : Basis ι B M) (u : Basis J B H)
  (a : M →ₗ[B] V) (b : H →ₗ[B] (G → V)) (δ : M →ₗ[B] H)
  (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L (a x) = b (δ x))
  (closed : ∀ y, d1 L (b y) = 0)
  (ind₀ : LinearIndependent k (fun i => p (a (e i))))
  (ind₁ : LinearIndependent k (fun i g => p (b (u i) g)))

include res nil ps ind₀ ind₁ in
theorem short_projective : (Positive.short a b δ lc chain closed).Terms := by
  letI := Module.Projective.of_basis e
  letI := Module.Projective.of_basis u
  refine Positive.short_terms a b δ lc chain closed
    (split_of_independent res nil p ps e a ind₀).injective ?_
  exact fun _ _ h => (split_one res nil p ps u b lc ind₁).injective (Subtype.ext h)

include res nil ps ind₀ ind₁ in
/-- The residue comparison proves splitting over B. The second map can
be any ring quotient, with its own chosen bases and short differential.
Equality on the columns is the only comparison of the two local models. -/
theorem Terms.short {φ : B →+* S} (onto : Function.Surjective φ)
    (ρ : V →+ W) (smul : ∀ r v, ρ (r • v) = φ r • ρ v)
    (ker : ∀ v, ρ v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule B V))
    (e' : Basis ι S M') (u' : Basis J S H')
    (a' : M' →ₗ[S] W) (b' : H' →ₗ[S] (G → W)) (δ' : M' →ₗ[S] H')
    (lc' : ∀ y, LC₁ N (b' y)) (chain' : ∀ x, d0 L' (a' x) = b' (δ' x))
    (closed' : ∀ y, d1 L' (b' y) = 0)
    (cols₀ : ∀ i, ρ (a (e i)) = a' (e' i))
    (cols₁ : ∀ i g, ρ (b (u i) g) = b' (u' i) g) :
    Terms ρ (RingHom.ker φ) (Positive.short a b δ lc chain closed)
      (Positive.short a' b' δ' lc' chain' closed') := by
  have s₀ := split_of_independent res nil p ps e a ind₀
  have s₁ := split_one res nil p ps u b lc ind₁
  refine ⟨Descent.of_split s₀.range ker (image_of_columns onto ρ smul e e' a a' cols₀),
    Descent.one _ (split_range_inclusion b lc s₁) ker ?_, Descent.bot _ _⟩
  exact image_of_columns onto (ρ.compLeft G) (fun r x => funext fun g => smul r (x g))
    u u' b b' (fun i => funext (cols₁ i))

end Selmer.PositiveQuotient

#print axioms Selmer.PositiveQuotient.split_one
#print axioms Selmer.PositiveQuotient.short_projective
#print axioms Selmer.PositiveQuotient.Terms.short
