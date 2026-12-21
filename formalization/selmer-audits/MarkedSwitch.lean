import SwitchDifference

/-!
# One marked direction inside a prime-power switch array

The hypotheses below track Selmer.SwitchRing.frobenius_of_realization
from SwitchAny. The finite prefix ring, its nilpotence, the signs,
the reduction to the first digit and the attained top coefficient are
now connected to the reading tested by prescribed_of_deform.
-/

set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch
open Selmer Selmer.SwitchRing
open ContinuousFibre ResidualRows Boundary Subcomplex ScalarRealization
  ScalarRealization.Compact ExcisionTrace Matrix DualNumber TrivSqZeroExt
  ProjectiveTables Normalize Duality Frobenius
open scoped Selmer.Pairing
attribute [local instance] JetRing.finite TraceExtension.dual_finite

open ActionSwitch ActionSwitch.Sources ActionSwitch.Sources.Origin
  KummerAction LocalQuotient CochainLift OldPrimes ResidualSplitting

variable {k : Type} {R Γ S W I d O₁ Rw Col : Type*}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [Group Γ] [Fintype S] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype O₁] [DecidableEq O₁] [Fintype Rw] [DecidableEq Rw]
  [Fintype Col] [DecidableEq Col] (sel : Rw → Col) (probe : Probe k (Difference.graph sel)) [Fintype d] [DecidableEq d]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p exp nS : ℕ} [NeZero p] [NeZero nS] (hS : nS = p^(exp+1)) (hc : (p : k) = 0) {a : Γ →* Matrix I I R} {ν : Γ →* Switches (Positions O₁ Rw Col) nS}
  {F : Diagram A (universal a ν) N O} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches (Positions O₁ Rw Col) nS)) (I → GroupRing R (Switches (Positions O₁ Rw Col) nS))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches (Positions O₁ Rw Col) nS)}
  {redV : (I → GroupRing R (Switches (Positions O₁ Rw Col) nS)) →+ W}
  {n : ℕ} {ω : Γ →* ZMod n} {hn : 0 < n}
  {T : MixedTrace.Data A ω N O} {φ : ZMod n →+* GroupRing R (Switches (Positions O₁ Rw Col) nS)}
  {Λ₂ U T₀ : Type*} [Group Λ₂] [Fintype T₀]
  {B : Sites Λ₂ U} {e : Retain U T₀} {r : Arrow B A}
  [DecidableEq T₀] {Γ₀ Δ₀ S₀ Fld : Type*} [Group Γ₀] [Group Δ₀] [Field Fld]
  {fC : Translation.Form probe.prior.R (I → probe.prior.R)} {c : Cochain fC Γ₀ d}
  {N' : Λ₂ → Filter Λ₂} {O' : ∀ v, B.D v → Filter (B.D v)}
  {A₀ : Sites Δ₀ S₀} {N₀ : Δ₀ → Filter Δ₀} {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)}
  {Lold : Δ₀ →* Module.End probe.prior.R (I → probe.prior.R)} {C₁ : Diagram A₀ Lold N₀ O₀} {χC : Δ₀ →* probe.prior.R}
  {A₁ : Sites Γ₀ T₀} {old : Finset T₀} {X : Sources k A₁ N'}
  (Y₀ : Origin X c C₁ χC)
  {Lres : Λ₂ →* Module.End k W} (jred : JetReduction c X.π f₀ Lres)
  {roots : Roots k Fld} {actFld : Γ₀ →* (Fld →+* Fld)}
  {places : KummerAction.Places roots actFld A₁ old} (marks : MarkedRoots places)
  (eqχ : c.χ = roots.cyclo actFld (algebraMap k probe.prior.R))
  (res₀ : Residue jred old) (lost : Y₀.Lost)
  (matchAt : ∀ v, v ∉ old → v ≠ A₁.q₀ → v ≠ A₁.q₁ → marks.MatchAt v)


variable
  {small : ScalarRealization.Data X.full ((roots.χ actFld).comp X.π) N' X.O}
  {E : Diagram X.full ((Jet.L c ((Y₀.input jred marks eqχ (probe.prior.unit_for jred.ρ) res₀ lost matchAt).dir)).comp X.π) N' X.O}
  (G₁ : Diagram X.full Lres N' X.O)
  (loclift : Y₀.LocalLift E old)
  (charts₁ : Chart.Family jred.jet (JetRing.m jred.ρ.toRingHom)
    (Jet.form fC) ((Jet.chi c).comp X.π) f₀ ((roots.χ actFld).comp X.π) E G₁)
  (inv : (Y₀.input jred marks eqχ (probe.prior.unit_for jred.ρ) res₀ lost matchAt).Invariants X.joint small)
  {Lbase : Δ₀ →* Module.End k W} {C₀ : Diagram A₀ Lbase N₀ O₀}
  (base₀ : Chart.Family jred.p (RingHom.ker jred.ρ.toRingHom) fC χC f₀
    (jred.ρ.toMonoidHom.comp χC) C₁ C₀)
  (classes : Classes (RingHom.ker jred.ρ.toRingHom) C₁.differential₀ C₁.differential₁ Y₀.x.linear)
  (desc : OldContinuous.Descent C₀ G₁ Y₀.π)
  {red : Chart.Transition redV f χ f₀ (((roots.χ actFld).comp X.π).comp r.φ) (universal a ν) L₀}
  {charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ (((roots.χ actFld).comp X.π).comp r.φ) F G}

  {H : Diagram B ((Jet.L c ((Y₀.input jred marks eqχ (probe.prior.unit_for jred.ρ) res₀ lost matchAt).dir)).comp X.π) N' O'}
  {K₀ : Diagram (e.old B) ((Jet.L c ((Y₀.input jred marks eqχ (probe.prior.unit_for jred.ρ) res₀ lost matchAt).dir)).comp X.π) N' (e.filters B O')}
  {F' : Diagram A ((Jet.L c ((Y₀.input jred marks eqχ (probe.prior.unit_for jred.ρ) res₀ lost matchAt).dir)).comp (X.π.comp r.φ)) N O}
  {χ' : Γ →* probe.prior.R[ε]} {pr : Jet.V probe.prior.R (I → probe.prior.R) →+ W}
  {red' : Chart.Transition pr (Jet.form fC) χ' f₀ (((roots.χ actFld).comp X.π).comp r.φ)
    ((Jet.L c ((Y₀.input jred marks eqχ (probe.prior.unit_for jred.ρ) res₀ lost matchAt).dir)).comp (X.π.comp r.φ)) L₀}
  {charts' : Chart.Family pr (RingHom.ker red'.ρ) (Jet.form fC) χ' f₀ (((roots.χ actFld).comp X.π).comp r.φ) F' G}
  {D' : MixedModel.Data red' charts'}

include loclift inv base₀ classes desc in
set_option maxHeartbeats 7600000 in
set_option maxRecDepth 6000 in
/-- Evaluate a fixed model. For the prefix truncated in degree n+1 the
values at the two marks must agree up to degree n-1. -/
theorem marked_reading [∀ v, FiniteDimensional k (HAt X.full Lres X.O v)]
    (odd : (2 : k) ≠ 0)
    (nondeg : ∀ x, (∀ y, f₀.pair x y = 0) → x = 0)
    (dims : ∀ v, Module.finrank k (HAt X.full Lres X.O v) ≤
      2 * Module.finrank k (positiveAt G₁ v))
    (dual : ∀ v, PlaceDual (L := Lres) f₀ small v)
    (pt : CompactDuality X.full Lres N' X.O f₀ small.base)
    (glob : GlobalDuality X.full Lres N' X.O f₀ small.base)
    (topDual : ContinuousTail.TopDuality G₁)
    (cd : charts₁.residualTail.FieldCD)
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    {Δ : Matrix d d (GroupRing R (Switches (Positions O₁ Rw Col) nS))} (src : D.model.Realizes b Δ)
    (ρ : R →+* k) (res : red.ρ = residue (Switches (Positions O₁ Rw Col) nS) ρ)
    (η : Γ → Fin nS) (inverse : ∀ g, (ν g).toAdd (Sum.inr probe.last) = -η g)
    (direction : ∀ g, ((Y₀.input jred marks eqχ (probe.prior.unit_for jred.ρ) res₀ lost matchAt).dir).ψ (X.π (r.φ g)) = ((lowerExponent hS (η g)).val : probe.prior.R))
    (base : ∀ g x, c.L (X.π (r.φ g)) x = («prefix» probe.t probe.sq (probe.hc (cast_order_zero hS hc)) (ν g)).fst • ((a g).map ((algebraMap k probe.prior.R).comp ρ) *ᵥ x))
    (one : ∀ v x, x ∈ (F.pos v).u1 →
      (fun g => readVector ((algebraMap probe.prior.R probe.prior.R[ε]).comp ((algebraMap k probe.prior.R).comp ρ)) probe.t probe.sq (probe.hc (cast_order_zero hS hc)) (flow probe.prior.R I) (x g)) ∈ (F'.pos v).u1)
    (two : ∀ v z, z ∈ (F.pos v).u2 → (fun g h =>
      readVector ((algebraMap probe.prior.R probe.prior.R[ε]).comp ((algebraMap k probe.prior.R).comp ρ)) probe.t probe.sq (probe.hc (cast_order_zero hS hc)) (flow probe.prior.R I) (z g h)) ∈ (F'.pos v).u2)
    (reduce : ∀ x, pr (readVector ((algebraMap probe.prior.R probe.prior.R[ε]).comp ((algebraMap k probe.prior.R).comp ρ)) probe.t probe.sq (probe.hc (cast_order_zero hS hc)) (flow probe.prior.R I) x) = redV x)
    (added : e.Added H K₀) (P : r.Fits H F')
    (u : ScalarRealization.Data (e.old B) ((roots.χ actFld).comp X.π) N' (e.filters B O'))
    (v : ScalarRealization.Data A (((roots.χ actFld).comp X.π).comp r.φ) N O)
    (cond : ∀ j, Conditions (((roots.χ actFld).comp X.π).comp (B.loc j)) (O' j)) (i : T₀ ↪ S)
    (extra : ∀ w ∉ Set.range i, r.j w ∉ Set.range e.i)
    (matchOld : ∀ z (b : ∀ j, (cond j).H2),
      (e.drop B).contribution (e.continuous B N' O') u z (cond (e.i z)) (b (e.i z)) =
        r.contribution P.continuous v (i z) (cond (r.j (i z))) (b (r.j (i z))))
    (van : Vanishing ((roots.χ actFld).comp X.π) N') (van' : Vanishing (((roots.χ actFld).comp X.π).comp r.φ) N)
    (scalars : ∀ a, red'.ρ (algebraMap k probe.prior.R[ε] a) = a)
    (norm : D'.Normalized v) (normSrc : D.model.Normalized v)

    (site_eq : X.full = e.old B) (filters_eq : HEq X.O (e.filters B O'))
    (diagram_eq : HEq E K₀) (scalar_eq : HEq small u)
    (reps : ∀ j, ∃ z : selmerCycles G,
      z.val = (fun g => pr (Jet.incl probe.prior.R (Y₀.x.global (Y₀.π (r.φ g)) j))) ∧ classOfGlobal G z = b j)

    (B₀ : Matrix d d R)
    (achieve : target places eqχ odd =
      B₀.map (fun x => probe.value (Difference.prescribed (ρ x) sel))) :
    Δ.map (reading probe ρ (cast_order_zero hS hc)) =
      Pairing.deform 0 (B₀.map (fun x => probe.value (Difference.prescribed (ρ x) sel))) := by
  have hc₀ : (p : probe.prior.R) = 0 := by
    rw [← map_natCast (algebraMap k probe.prior.R),hc,map_zero]
  have he := probe.prior.unique jred.ρ
  have nil : RingHom.ker jred.ρ.toRingHom ^ ((Difference.graph sel).erase probe.last).card.succ = ⊥ := by
    rw [he]
    exact probe.prior.nil
  have high : ∀ i j, target places eqχ odd i j ∈
      RingHom.ker jred.ρ.toRingHom ^ ((Difference.graph sel).erase probe.last).card := by
    intro i j
    rw [achieve,Matrix.map_apply,he]
    exact probe.high _
  rw [← achieve]
  exact frobenius_of_realization Y₀ jred marks eqχ (probe.prior.unit_for jred.ρ)
    res₀ lost matchAt G₁ loclift charts₁ inv base₀ classes desc odd nondeg dims dual
    pt glob topDual cd D b src ρ res probe.t probe.sq (probe.hc (cast_order_zero hS hc))
    (Sum.inr probe.last) probe.eps probe.other η inverse
    (fun g => (direction g).trans (cast_lower hS hc₀ (η g))) base one two reduce
    added P u v cond i extra matchOld van van' scalars norm normSrc site_eq filters_eq
    diagram_eq scalar_eq reps _ nil high

section Arithmetic

variable {J k' : Type} [CommRing J] [StarRing J] [Field k']
    {d' O₂ Rw' Col' : Type*} [Fintype O₂] [DecidableEq O₂]
    [Fintype Rw'] [DecidableEq Rw'] [Fintype Col'] [DecidableEq Col']
    {p' exp' nS' m : ℕ} [NeZero nS']
    (C : Cyclo.Data J k' nS') (hS' : nS' = p'^(exp'+1)) (hm : 0 < m)
    (Δ : Matrix d' d' (GroupRing (C.R m) (Switches (Positions O₂ Rw' Col') nS')))
    (B₀ : Matrix d' d' (C.R m))

/-- The finite difference at the actual integral root follows from one
marked reading per transversal of the same realized matrix. -/
theorem cyclotomic_bitdiff (outside : O₂ → Bool) (bits : Difference.Bits Rw' Col')
    (marks : ∀ c : Rw' → Col', ∃ P : Probe k' (Difference.graph c),
      Δ.map (reading P (C.residue hm) (cast_order_zero hS' (char_p C hS'))) =
        Pairing.deform 0 (B₀.map (fun a => P.value (Difference.prescribed (C.residue hm a) c))))
    (i j : d') :
    C.fJ m C.π ^ (Fintype.card Rw' + 1) ∣
      ((∑ η, Difference.sign (C.R m) η •
          Δ.map (specialize (C.reduced_root m) (bitVector nS' (labels outside bits η)))) -
        C.fJ m C.π ^ Fintype.card Rw' •
          ∑ t, (∏ l, Difference.gap (C.R m) bits l t) • B₀) i j := by
  have hs : C.fJ m C.u = 1 + C.fJ m C.π := by
    rw [Cyclo.Data.π,map_sub,map_one]
    abel
  exact bitdiff_of_readings (C.residue hm) (cast_order_zero hS' (char_p C hS')) Δ B₀
    (C.fJ m C.π) (C.residue_kernel hm) (C.reduced_root m) hs outside bits
    (prescribed_of_deform _ _ _ _ marks) i j

end Arithmetic

end ECPoints.PrimePowerSwitch
