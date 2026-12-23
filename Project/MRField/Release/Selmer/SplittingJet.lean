import MRField.Release.Selmer.SplittingRank
import MRField.Release.Selmer.ContinuousTail

/-!
# Numerical rank condition for the continuous infinitesimal switch
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows
open DualNumber TrivSqZeroExt Frobenius Boundary Filter RawFibre Subcomplex ContinuousFibre
open ResidualSplitting
open scoped Selmer.Pairing

section Bridge

variable {E V G S : Type*} [CommRing E] [AddCommGroup V] [Module E V] [Group G]
  {A : Sites G S} {N : G → Filter G} {L : G →* Module.End E V}
  {O : ∀ v, A.D v → Filter (A.D v)} (F : Diagram A L N O)
  (U : ContinuousTail.Extension F) (I : Ideal E)

private theorem card_of_cycles {R B X Y Z : Type*} [CommRing R]
    [AddCommGroup B] [Module R B] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (a : B →ₗ[R] X) (d : X →ₗ[R] Y) (g : X →ₗ[R] Z) (m : Ideal R)
    (eq : cycles m d = cycles m g) :
    Nat.card (cohomology m a d) = Nat.card (cohomology m a g) := by
  let count (K : Submodule R X) :=
    Nat.card (↥K ⧸ (LinearMap.range a ⊔ m • (⊤ : Submodule R X)).comap K.subtype)
  exact congrArg count eq

theorem bridge_card : Nat.card (cohomology I F.differential₁ F.differential₂) =
    Nat.card (cohomology I F.differential₁ U.g) := by
  have e : cycles I F.differential₂ = cycles I U.g := by
    apply Submodule.ext
    intro x
    change F.differential₂ x ∈ I • (⊤ : Submodule E F.Z) ↔
      U.bridge (F.differential₂ x) ∈ I • (⊤ : Submodule E (U.C 0))
    rw [ProjectiveTables.equiv_mem I U.bridge,LinearEquiv.symm_apply_apply]
  exact card_of_cycles F.differential₁ F.differential₂ U.g I e

end Bridge


variable {R k W V Γ Λ ι : Type*} [CommRing R] [Field k] [Algebra k R]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module k V]
  [Group Γ] [Group Λ] [StarRing R] [StarRing k]
  {f : Translation.Form R W} {f₀ : Translation.Form k V} {L₀ : Λ →* Module.End k V}
  {S J : Type*} [Fintype S] [Fintype J] [Finite k] [TrivialStar k]
  [Fintype ι] [DecidableEq ι]
  [Finite R[ε]] {m : Ideal R[ε]} [m.IsMaximal] {n : ℕ}
  {H : Sites Λ S} {χ₀ : Λ →* k}
  {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}

set_option maxHeartbeats 1600000 in
/-- Numerical condition used by the continuous switch. The global
independence test concerns only the original degree-one classes. -/
theorem jet_card (c : Cochain f Γ ι) (dir : Direction Γ R) (π : Λ →* Γ)
    (T : ScalarRealization.Data H χ₀ N O)
    (E : Diagram H ((Jet.L c dir).comp π) N O) (G : Diagram H L₀ N O)
    (U : ContinuousTail.Extension E)
    (hI : m ^ n = ⊥) (hχ : ∀ g, c.χ (π g) = algebraMap k R (χ₀ g))
    (red : JetReduction c π f₀ L₀)
    (positives : ∀ v, PositiveTerms red.jet m (E.pos v) (G.pos v))
    (good : ∀ v, (G.pos v).Good f₀ (χ₀.comp (H.loc v)))
    (vanish : ∀ v, Erase (G.pos v)) (frame : Half H L₀ O (plus G) J)
    (tateDual : LocalDuality H L₀ O f₀ T.base)
    (pt : CompactDuality H L₀ N O f₀ T.base)
    (globalDual : GlobalDuality H L₀ N O f₀ T.base)
    (pos : ∀ v, (E.pos v).Terms)
    (low : ∀ v, LowTerms red.jet (E.pos v) (G.pos v))
    (linear : ∀ a x, red.p (a • x) = red.ρ a • red.p x)
    (j : (ι → R[ε]) →ₗ[R[ε]] E.X)
    (closed : ∀ x, E.differential₁ (j x) ∈ m • (⊤ : Submodule R[ε] E.Y))
    (test : BasisTest G (columns E G low j))
    (globalInd : ∀ a w, Bar.d0 L₀ w = (columns E G low j a).val.1 → a = 0) :
    Nat.card (cohomology m E.differential₀ E.differential₁) =
      Nat.card (cohomology m E.differential₁ U.g) := by
  have lag := diagram_maximal T.base_descends (red.sim hχ) tateDual G good vanish frame
  obtain ⟨e⟩ := diagram_rank G good T.base_descends (red.sim hχ) vanish tateDual lag pt globalDual
    E hI pos (red.jet_iff linear hI) red.onto (red.action dir) positives low
    (red.jet_smul linear) red.aug_surjective (red.maximal hI) j closed test globalInd
  exact (Nat.card_congr e.toEquiv).trans (bridge_card E U m)

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.bridge_card
#print axioms Selmer.ResidualRows.jet_card

