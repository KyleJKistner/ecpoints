import Bridge.HaarFiniteJetTest

/-!
# The geometric one-pair comparison for a ring test

This instance-independent statement applies the archived comparison to
a fixed finite realization. The only prescribed matrix equality concerns
the marked Frobenius values, before applying the comparison theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 7800
set_option maxErrors 6

open Module (Basis)
noncomputable section
namespace ECPoints.Conductor.HaarFinite
open Selmer Selmer.SwitchRing
open ContinuousFibre ResidualRows Boundary Subcomplex ScalarRealization
  ScalarRealization.Compact ExcisionTrace Matrix DualNumber TrivSqZeroExt
  ProjectiveTables Normalize Duality Frobenius
open scoped Selmer.Pairing
attribute [local instance] JetRing.finite TraceExtension.dual_finite

open ActionSwitch ActionSwitch.Sources ActionSwitch.Sources.Origin
  KummerAction LocalQuotient CochainLift OldPrimes ResidualSplitting

variable {k : Type} {R Γ S W I ι d : Type*}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [Group Γ] [Fintype S] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p : ℕ} [NeZero p] {a : Γ →* Matrix I I R} {ν : Γ →* Selmer.SwitchRing.Switches ι p}
  {F : Diagram A (universal a ν) N O} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Selmer.SwitchRing.Switches ι p)) (I → GroupRing R (Selmer.SwitchRing.Switches ι p))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Selmer.SwitchRing.Switches ι p)}
  {redV : (I → GroupRing R (Selmer.SwitchRing.Switches ι p)) →+ W}
  {n : ℕ} {ω : Γ →* ZMod n} {hn : 0 < n}
  {T : MixedTrace.Data A ω N O} {φ : ZMod n →+* GroupRing R (Selmer.SwitchRing.Switches ι p)}
  {Λ₂ U T₀ : Type*} [Group Λ₂] [Fintype T₀]
  {B : Sites Λ₂ U} {e : Retain U T₀} {r : Arrow B A}
  [DecidableEq T₀] {C Γ₀ Δ₀ S₀ Fld : Type*} [CommRing C] [StarRing C] [Algebra k C]
  [Finite C] [FiniteDimensional k C] [Group Γ₀] [Group Δ₀] [Field Fld]
  {fC : Translation.Form C (I → C)} {c : Cochain fC Γ₀ d}
  {N' : Λ₂ → Filter Λ₂} {O' : ∀ v, B.D v → Filter (B.D v)}
  {A₀ : Sites Δ₀ S₀} {N₀ : Δ₀ → Filter Δ₀} {O₀ : ∀ v, A₀.D v → Filter (A₀.D v)}
  {Lold : Δ₀ →* Module.End C (I → C)} {C₁ : Diagram A₀ Lold N₀ O₀} {χC : Δ₀ →* C}
  {A₁ : Sites Γ₀ T₀} {old : Finset T₀} {X : Sources k A₁ N'}
  (Y₀ : Origin X c C₁ χC)
  {Lres : Λ₂ →* Module.End k W} (jred : JetReduction c X.π f₀ Lres)
  {roots : Roots k Fld} {actFld : Γ₀ →* (Fld →+* Fld)}
  {places : KummerAction.Places roots actFld A₁ old} (marks : MarkedRoots places)
  (eqχ : c.χ = roots.cyclo actFld (algebraMap k C))
  (J : JetTest k C d ν)
  (res₀ : Residue jred old) (lost : Y₀.Lost)
  (matchAt : ∀ v, v ∉ old → v ≠ A₁.q₀ → v ≠ A₁.q₁ → marks.MatchAt v)


variable
  {small : ScalarRealization.Data X.full ((roots.χ actFld).comp X.π) N' X.O}
  {E : Diagram X.full ((Jet.L c ((Y₀.input jred marks eqχ (J.units jred.ρ) res₀ lost matchAt).dir)).comp X.π) N' X.O}
  (G₁ : Diagram X.full Lres N' X.O)
  (loclift : Y₀.LocalLift E old)
  (charts₁ : Chart.Family jred.jet (JetRing.m jred.ρ.toRingHom)
    (Jet.form fC) ((Jet.chi c).comp X.π) f₀ ((roots.χ actFld).comp X.π) E G₁)
  (inv : (Y₀.input jred marks eqχ (J.units jred.ρ) res₀ lost matchAt).Invariants X.joint small)
  {Lbase : Δ₀ →* Module.End k W} {C₀ : Diagram A₀ Lbase N₀ O₀}
  (base₀ : Chart.Family jred.p (RingHom.ker jred.ρ.toRingHom) fC χC f₀
    (jred.ρ.toMonoidHom.comp χC) C₁ C₀)
  (classes : Classes (RingHom.ker jred.ρ.toRingHom) C₁.differential₀ C₁.differential₁ Y₀.x.linear)
  (desc : OldContinuous.Descent C₀ G₁ Y₀.π)
  {red : Chart.Transition redV f χ f₀ (((roots.χ actFld).comp X.π).comp r.φ) (universal a ν) L₀}
  {charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ (((roots.χ actFld).comp X.π).comp r.φ) F G}

  {H : Diagram B ((Jet.L c ((Y₀.input jred marks eqχ (J.units jred.ρ) res₀ lost matchAt).dir)).comp X.π) N' O'}
  {K₀ : Diagram (e.old B) ((Jet.L c ((Y₀.input jred marks eqχ (J.units jred.ρ) res₀ lost matchAt).dir)).comp X.π) N' (e.filters B O')}
  {F' : Diagram A ((Jet.L c ((Y₀.input jred marks eqχ (J.units jred.ρ) res₀ lost matchAt).dir)).comp (X.π.comp r.φ)) N O}
  {χ' : Γ →* C[ε]} {pr : Jet.V C (I → C) →+ W}
  {red' : Chart.Transition pr (Jet.form fC) χ' f₀ (((roots.χ actFld).comp X.π).comp r.φ)
    ((Jet.L c ((Y₀.input jred marks eqχ (J.units jred.ρ) res₀ lost matchAt).dir)).comp (X.π.comp r.φ)) L₀}
  {charts' : Chart.Family pr (RingHom.ker red'.ρ) (Jet.form fC) χ' f₀ (((roots.χ actFld).comp X.π).comp r.φ) F' G}
  {D' : MixedModel.Data red' charts'}

include loclift inv base₀ classes desc in
/-- Invoke the fixed-realization theorem with all geometric data unchanged. -/
theorem JetTest.of_realization [∀ v, FiniteDimensional k (HAt X.full Lres X.O v)]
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
    {Δ : Matrix d d (GroupRing R (Selmer.SwitchRing.Switches ι p))} (src : D.model.Realizes b Δ)
    (ρ : R →+* k) (res : red.ρ = residue (Selmer.SwitchRing.Switches ι p) ρ)
    (direction : ∀ g, ((Y₀.input jred marks eqχ (J.units jred.ρ) res₀ lost matchAt).dir).ψ (X.π (r.φ g)) = ((J.η g).val : C))
    (base : ∀ g x, c.L (X.π (r.φ g)) x = («prefix» J.t J.sq J.order (ν g)).fst • ((a g).map ((algebraMap k C).comp ρ) *ᵥ x))
    (one : ∀ v x, x ∈ (F.pos v).u1 →
      (fun g => readVector ((algebraMap C C[ε]).comp ((algebraMap k C).comp ρ)) J.t J.sq J.order (flow C I) (x g)) ∈ (F'.pos v).u1)
    (two : ∀ v z, z ∈ (F.pos v).u2 → (fun g h =>
      readVector ((algebraMap C C[ε]).comp ((algebraMap k C).comp ρ)) J.t J.sq J.order (flow C I) (z g h)) ∈ (F'.pos v).u2)
    (reduce : ∀ x, pr (readVector ((algebraMap C C[ε]).comp ((algebraMap k C).comp ρ)) J.t J.sq J.order (flow C I) x) = redV x)
    (added : e.Added H K₀) (P : r.Fits H F')
    (u : ScalarRealization.Data (e.old B) ((roots.χ actFld).comp X.π) N' (e.filters B O'))
    (v : ScalarRealization.Data A (((roots.χ actFld).comp X.π).comp r.φ) N O)
    (cond : ∀ j, Conditions (((roots.χ actFld).comp X.π).comp (B.loc j)) (O' j)) (i : T₀ ↪ S)
    (extra : ∀ w ∉ Set.range i, r.j w ∉ Set.range e.i)
    (matchOld : ∀ z (b : ∀ j, (cond j).H2),
      (e.drop B).contribution (e.continuous B N' O') u z (cond (e.i z)) (b (e.i z)) =
        r.contribution P.continuous v (i z) (cond (r.j (i z))) (b (r.j (i z))))
    (van : Vanishing ((roots.χ actFld).comp X.π) N') (van' : Vanishing (((roots.χ actFld).comp X.π).comp r.φ) N)
    (scalars : ∀ a, red'.ρ (algebraMap k C[ε] a) = a)
    (norm : D'.Normalized v) (normSrc : D.model.Normalized v)

    (site_eq : X.full = e.old B) (filters_eq : HEq X.O (e.filters B O'))
    (diagram_eq : HEq E K₀) (scalar_eq : HEq small u)
    (reps : ∀ j, ∃ z : selmerCycles G,
      z.val = (fun g => pr (Jet.incl C (Y₀.x.global (Y₀.π (r.φ g)) j))) ∧ classOfGlobal G z = b j)
    (value : target places eqχ odd = J.Z) :
    J.Holds ρ Δ := by
  unfold JetTest.Holds
  rw [← value]
  refine Selmer.SwitchRing.frobenius_of_realization
    Y₀ jred marks eqχ (J.units jred.ρ) res₀ lost matchAt
    G₁ loclift charts₁ inv base₀ classes desc odd nondeg dims dual pt glob topDual cd
    D b src ρ res J.t J.sq J.order J.h J.eps J.other J.η J.inverse direction base
    one two reduce added P u v cond i extra matchOld van van' scalars norm normSrc
    site_eq filters_eq diagram_eq scalar_eq reps J.degree (J.nil jred.ρ) ?_
  rw [value]
  exact J.high jred.ρ

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.JetTest.of_realization
