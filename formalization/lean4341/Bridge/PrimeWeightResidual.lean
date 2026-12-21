import Bridge.PrimeWeightWitness

/-!
# Weighted ordinary residual comparison

Adapted from Selmer.SwitchResidual, with the direction supplied
by a Weight.Witness on the finite recording square.
-/
open Module (Basis)
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Weight
open Selmer Cyclotomic KummerAction Frobenius Boundary Inflation CochainLift OldPrimes
  DualNumber TrivSqZeroExt ContinuousFibre ResidualRows ProjectiveTables Primitive
open Matrix Reduction ResidualSplitting Selmer.ActionSwitch Filter
open scoped Selmer.Pairing

variable {k F R Γ Λ S W V ι : Type*} [Field k] [Field F] [Group Γ] [Group Λ]
  [CommRing R] [StarRing R] [Algebra k R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ ι} {D : Roots k F}
  {L : Γ →* (F →+* F)} {A : Sites Γ S} {H : Sites Λ S}
  {old : Finset S} [DecidableEq S] [Fintype S] {N : Λ → Filter Λ} {O : ∀ v, H.D v → Filter (H.D v)}
  [FiniteDimensional k R]
  {s : Square H A}
  {T : ScalarRealization.Data H ((D.χ L).comp s.π) N O}
  {dir : Direction Γ R} {E : Diagram H ((Jet.L c dir).comp s.π) N O}
  {u : S → ι → W}


variable [Fintype ι] [DecidableEq ι] [StarRing k] [TrivialStar k]
  [AddCommGroup V] [Module k V] {f₀ : Translation.Form k V}
  {L₀ : Λ →* Module.End k V} (red : JetReduction c s.π f₀ L₀)
  (G : Diagram H L₀ N O)

namespace Witness
variable (J : Witness s T E old u)
  (low : ∀ v, LowTerms red.jet (E.pos v) (G.pos v))

set_option maxHeartbeats 600000 in
omit [TrivialStar k] in
theorem global_eq (a : ι → k) :
    (ResidualRows.columns E G low J.columns a).val.1 = globalColumns red a := by
  let b := ResidualRows.columns E G low J.columns
  let π := (LinearMap.fst k (Λ → V) _).comp G.X.subtype
  have eq : π.comp b = globalColumns red := by
    apply (Pi.basisFun k ι).ext
    intro i
    rw [globalColumns, Basis.constr_basis,Pi.basisFun_apply]
    change (ResidualRows.columns E G low J.columns (Pi.single i 1)).val.1 = _
    rw [column_apply]
    change (fun g => red.p (Jet.fst ((E.lift u J.contains (Pi.single i 1)).val.1 g))) = _
    rw [E.reprs]
    rfl
  exact LinearMap.congr_fun eq a


variable [Finite R] [Finite k] [Module.Free R W] [Module.Finite R W]
  (U : ContinuousTail.Extension E)
  [∀ v, Module.Free R[ε] (U.U v)] [∀ v, Module.Finite R[ε] (U.U v)]
  {ιloc : Type*} [Fintype ιloc]

include low in
set_option maxHeartbeats 3500000 in
theorem from_ordinary
    (odd : (2 : k) ≠ 0)
    (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
    (onto : Function.Surjective s.π)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (positives : ∀ v, PositiveTerms red.jet (JetRing.m red.ρ.toRingHom) (E.pos v) (G.pos v))
    (good : ∀ v, (G.pos v).Good f₀ (((D.χ L).comp s.π).comp (H.loc v)))
    (vanish : ∀ v, Erase (G.pos v))
    (compare : ∀ v, LocalComparison (G.pos v))
    (frame : Half H L₀ O (plus G) ιloc)
    (tateDual : LocalDuality H L₀ O f₀ T.base)
    (pt : CompactDuality H L₀ N O f₀ T.base)
    (globalDual : GlobalDuality H L₀ N O f₀ T.base)
    (basis : GlobalBasis G (globalColumns red))
    (degree2 : ∀ v, (E.pos v).u2 = values2 (U.U v) (O v))
    (cd : U.AboveTwo (JetRing.m red.ρ.toRingHom))
    (surj : U.Onto (JetRing.m red.ρ.toRingHom) 1) :
    let := JetRing.maximal_alg red.ρ
    Identified (JetRing.m red.ρ.toRingHom) (JetRing.half k R)
      E.differential₀ E.differential₁ U.g U.d J.columns J.data.cups
      (J.result (JetRing.half_spec R odd)) := by

  let := JetRing.maximal_alg red.ρ
  let := JetRing.finite R
  let := jet_free R W
  let := jet_finite R W
  let := E.projective_B J.terms
  let m := JetRing.m red.ρ.toRingHom
  have nil : m ^ (Nat.card R + 1) = ⊥ := JetRing.nilpotent_of_units (ρ := red.ρ.toRingHom) units
  have fix := JetRing.fix (ρ := red.ρ.toRingHom) (JetRing.residue_star red.ρ
    (JetRing.ker_nilpotent (ρ := red.ρ.toRingHom) units) (D.star_base _))
  have hχ : ∀ g, c.χ (s.π g) = algebraMap k R (((D.χ L).comp s.π) g) := by
    rw [J.cyclo]; exact fun _ => rfl
  obtain ⟨γ,hγ⟩ := onto (A.σ A.q₀)
  have hs : c.Silent (s.π γ) := by rw [hγ]; exact (J.marks A.q₀ (Or.inl rfl)).1
  have h₀ := silent_jet E nil γ hs
  have lin := red.smul_of_pair nondeg
  have closed := E.cycle₁ u J.K J.gen J.ho J.marks J.fixed J.contains (m := m)
  let b := ResidualRows.columns E G low J.columns
  have hb (a : ι → k) : G.differential₁ (b a) = 0 := by
    choose x hx using fun i => red.aug_surjective (a i)
    have eq : b a = ⟨_,reduce_one E G low (J.columns x)⟩ := by
      apply Subtype.ext
      rw [← show red.aug ∘ x = a from funext hx]
      exact columns_apply E G low J.columns (red.jet_smul lin) x
    rw [eq]
    exact (reduce_cycle E G low nil J.terms (red.jet_iff lin nil) (red.action dir) _).mpr (closed _)

  have hg : GlobalBasis G (fun a => (b a).val.1) := by
    rw [show (fun a => (b a).val.1) = ⇑(globalColumns red) from
      funext (global_eq red G J low)]
    exact basis
  have htest := basis_of_global G compare b hb hg
  have hind := global_independent G b hg
  have one := jet_classes red E G low J.columns nil J.terms lin closed htest
  have card := jet_card c dir s.π T E G U nil hχ red positives good vanish frame
    tateDual pt globalDual J.terms low lin J.columns closed htest hind
  have radical := jet_radical c dir s.π T E G nil hχ red positives good vanish frame
    tateDual pt
  exact J.identify U (JetRing.half_spec R odd) nil fix h₀ one card
    (U.he m degree2 cd surj) (U.hh m cd) radical

end Witness
end ECPoints.Global.Prime.Excision.Weight

#print axioms ECPoints.Global.Prime.Excision.Weight.Witness.from_ordinary
