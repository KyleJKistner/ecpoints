import MRField.Release.ScoutFixedFinite

/-!
# Rank loss with ordinary local cocycles

The two occurrences of the sum of local fixed dimensions cancel.
Local conditions can be used directly as spaces of cocycles, with
all coboundaries included. The kernel consists of the dual cocycles
that annihilate every chosen local condition separately.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable (odd : 2 < p) {J : Finset Point}
    (C : ∀ v : J, Submodule (ZMod p) (localGal B v.val.2 → H))
    (P : Submodule (ZMod p) (GK B → H))
    (W : Submodule (ZMod p) (GK B → Dual (ZMod p) H))
    (useP : ∀ x ∈ P, ∀ v : J, localize v.val x ∈ C v)
    (boundaries : ∀ v : J, ∀ t : H, cob a v.val t ∈ C v)
local notation "R" => Row C

variable {N : Subgroup (GK B)} {E : Set (FinPlace B)}
    (w : Relaxed a N E J W)

variable (uniq : Set.InjOn (site B) J)
    (glob : ∀ x ∈ P, primal a (MonoidHom.id (GK B)) x)
    (out : ∀ x ∈ P, quiet_outside E J x)

include glob out in
theorem test_kernel (x : P) (t : J → H)
    (hz : locations C P useP x + constants a C boundaries t = 0) :
    x.val ∈ fixedSpace a E :=
  fixed_of_constants a E (glob _ x.property) (out _ x.property)
    (fun v => ⟨t v,congrArg (fun b : C v => b.val) (congrFun hz v)⟩)

include useP boundaries w uniq glob out in
theorem rank_bound [FiniteDimensional k H] [FiniteDimensional k P]
    [∀ v : J, FiniteDimensional k (C v)] [FiniteDimensional k (fixedSpace a E)]
    (c : ℕ) (prior : ∑ v ∈ J, finrank k (localFixed a v) ≤ finrank k W + c) :
    finrank k P + J.card * finrank k H ≤
      finrank k (annihilator odd C W) + ∑ v : J, finrank k (C v) +
        finrank k (fixedSpace a E) + c := by
  have := w.finite
  have : ∀ v : J, Module.Free k (C v) := fun v => Module.Free.of_divisionRing k _
  have const_bound := constants_rank a C boundaries
  rw [← Finset.sum_coe_sort] at prior
  have e := Defect.with_constants («D» := ↥W) (T := J → H) (L := Row C) P (fixedSpace a E)
    (locations C P useP) (constants a C boundaries)
    (test_kernel a C P useP boundaries glob out) (testsAt odd C W)
    (fun (x : P) (y : W) => reciprocity a odd w uniq (glob _ x.property) (out _ x.property) y.property)
    (fun (t : J → H) (y : W) => Finset.sum_eq_zero (fun v _ => kills_cob a v.val odd
      (w.crossed y.val y.property) (t v)))
    c (const_bound.trans prior)
  rw [← annihilator_dim,Module.finrank_pi_fintype] at e
  have hrow : finrank k R = ∑ v : J, finrank k (C v) := Module.finrank_pi_fintype ..
  simpa only [hrow,Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_coe] using e

end MRScout.Residual
#print axioms MRScout.Residual.test_kernel
#print axioms MRScout.Residual.rank_bound
