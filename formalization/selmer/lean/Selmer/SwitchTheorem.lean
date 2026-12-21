import Selmer.SwitchLifted
import Selmer.RowsAdjoint

/-!
# One marked switch from the old lifted classes

This formulation takes the matching at the fixed primes in terms of
power residues. Old columns can be obtained from a zero differential
by OldContinuous.Columns.ofZeroMatrix. An Origin is provided by
Origin.of_record for the quotient of the symmetrized old cochain.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ActionSwitch.Sources.Origin
open KummerAction LocalQuotient Frobenius Boundary CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Matrix
open scoped Selmer.Pairing

variable {k : Type} {F R Γ Λ S W V ι Δ S₀ : Type*}
  [Field k] [Group Γ] [Group Λ] [Group Δ] [Field F]
  [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W}
  {N : Λ → Filter Λ} {N₀ : Δ → Filter Δ} {A₀ : Sites Δ S₀}
  {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)} {Lold : Δ →* Module.End R W}
  {C : Diagram A₀ Lold N₀ O₀} {χ : Δ →* R}
  {A : Sites Γ S} {old : Finset S} {c : Cochain f Γ ι} {X : Sources k A N}
  (Y : Origin X c C χ)
  [Algebra k R] [StarRing k] [TrivialStar k] [AddCommGroup V] [Module k V]
  {f₀ : Translation.Form k V} {L₀ : Λ →* Module.End k V} (red : JetReduction c X.π f₀ L₀)
  [Finite R] [Finite W] [Finite k] [FiniteDimensional k R] [Module.Free R W] [Module.Finite R W]
  [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
  {D : Roots k F} {L : Γ →* (F →+* F)}
  {B : KummerAction.Places D L A old} (M : MarkedRoots B)
  (eqχ : c.χ = D.cyclo L (algebraMap k R))
  (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
  (res : Residue red old) (lost : Y.Lost)
  (matchAt : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → M.MatchAt v)

abbrev input := X.record M eqχ (Y.residual red units res lost) (M.fixed_of_match matchAt)


variable {T : ScalarRealization.Data X.full ((D.χ L).comp X.π) N X.O}
  {E : Diagram X.full
    ((Jet.L c (Y.input red M eqχ units res lost matchAt).dir).comp X.π) N X.O}
  (G : Diagram X.full L₀ N X.O)
  (U : Y.LocalLift E old)
  (charts : Chart.Family red.jet (JetRing.m red.ρ.toRingHom)
    (Jet.form f) ((Jet.chi c).comp X.π) f₀ ((D.χ L).comp X.π) E G)
  (inv : (Y.input red M eqχ units res lost matchAt).Invariants X.joint T)

def presentationData :=
  X.prepared M eqχ (Y.residual red units res lost) (M.fixed_of_match matchAt)
    red rfl G (Y.u U) charts units (Y.atFixed U) inv

set_option maxHeartbeats 2400000 in
theorem identify [FiniteDimensional k (LocalH1 X.full L₀ X.O)]
    (odd : (2 : k) ≠ 0)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (dimension : Module.finrank k (LocalH1 X.full L₀ X.O) ≤
      2 * Module.finrank k (positiveImage X.full L₀ X.O (plus G)))
    (tate : ∀ a, Cycle X.full L₀ X.O a →
      (∀ z, Cycle X.full L₀ X.O z → ResidualRows.tate X.full L₀ f₀ T.base a z = 0) →
      ∃ w, a = bd X.full L₀ w)
    (pt : CompactDuality X.full L₀ N X.O f₀ T.base)
    (globalDual : GlobalDuality X.full L₀ N X.O f₀ T.base)
    (basis : GlobalBasis G (Y.liftedColumns red))
    (cd : charts.residualTail.FieldCD)
    (surj : Function.Surjective (ContinuousTail.restrictionH2 G)) :
    let J := Y.presentationData red M eqχ units res lost matchAt G U charts inv
    letI := JetRing.maximal_alg red.ρ
    Identified (JetRing.m red.ρ.toRingHom) (JetRing.half k R)
      E.differential₀ E.differential₁ charts.tail.g charts.tail.d J.columns
      J.data.cups (target B eqχ odd) := by
  rw [← Y.lifted_eq red] at basis
  have hχ : ∀ g, c.χ (X.π g) = algebraMap k R (((D.χ L).comp X.π) g) := by
    rw [eqχ]; exact fun _ => rfl
  have tateDual := localDuality_of_nondegenerate G.action T.base_descends (red.sim hχ) tate
  exact X.identify M eqχ (Y.residual red units res lost) (M.fixed_of_match matchAt)
    red rfl G (Y.u U) charts units (Y.atFixed U) inv odd nondeg (half_of_dimension G dimension)
    tateDual pt globalDual basis cd surj

end Selmer.ActionSwitch.Sources.Origin

#print axioms Selmer.ActionSwitch.Sources.Origin.identify

