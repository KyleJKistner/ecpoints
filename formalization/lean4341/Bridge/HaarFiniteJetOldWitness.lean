import Bridge.HaarFiniteJetPrimitive

/-!
# Supplying the old action from the paired sites

A nonzero inertia residue can be normalized to one in the original
cyclic character. Distinct earlier sites then give the full signed
observation on the support actually used by the prefix diagram.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I T : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}


theorem inertia_unit {q : Nat.Primes} {φ : ProfileChar p k}
    (active : ∃ i ∈ inertia q, reducedCharacter φ (North.loc q i) ≠ 1) :
    ∃ i ∈ inertia q, φ (North.loc q i) = Multiplicative.ofAdd 1 := by
  obtain ⟨i, hi, hn⟩ := active
  let x := (φ (North.loc q i)).toAdd
  have hu : IsUnit x := by
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow p.property
      (Nat.succ_pos k)]
    intro hd
    apply hn
    apply Multiplicative.toAdd.injective
    change ZMod.castHom (dvd_pow_self p.val (Nat.succ_ne_zero k)) (ZMod p.val) x = 0
    rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  let y : ZMod (p.val ^ (k + 1)) := ↑hu.unit⁻¹
  refine ⟨i ^ y.val, (inertia q).pow_mem hi _, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [map_pow, map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  exact hu.unit.inv_val

variable (S : SwitchSource E χ δ) (u : T → I) [Fintype T]
  (left right : I → Nat.Primes) (aux : S.Auxiliary)
  (prior : ∀ i, PrimitivePair E (δ (u i)) (left (u i)) (right (u i)))
  (separate : ∀ i j, j ≠ i → right (u i) ≠ left (u j) ∧ right (u i) ≠ right (u j))

omit [Fintype T] in
include prior separate in
theorem paired_witnesses : InertiaWitnesses E (δ ∘ u) := by
  intro i
  obtain ⟨g, hg, he⟩ := inertia_unit (prior i).active₁
  refine ⟨right (u i), (prior i).quiet₁, g, hg, he, ?_⟩
  intro j ne
  exact (prior j).away _ (separate i j ne).1 (separate i j ne).2 g hg

namespace RetainedSites
variable {S} (B : RetainedSites S)

abbrev oldAction :=
  NorthBridge.action E p (allowed_good E p B.prime B.good)

theorem onto : Function.Surjective (Prime.project B.keep) := by
  intro a
  obtain ⟨g, rfl⟩ := π_surjective B.support a
  exact ⟨π S.sites g, π_projection B.keep g⟩

end RetainedSites

local notation "B" => pairedSites S u left right aux prior

include separate in
theorem paired_observation :
    ∃ obs : GKS (supQ (B).support) →* Multiplicative (T → ZMod p.val),
      (∀ g i, (obs (Prime.project (B).keep g)).toAdd i =
        ((SwitchRing.Frame.Arithmetic.ν S.changeBy g).toAdd (u i)).val) ∧
      IsolatedValues (B).oldAction obs := by
  refine S.signed_observation u (B).keep (B).oldAction
    (LinearEquiv.refl (ZMod p.val) (Leaf p)) ?_ (fun i => (prior i).lc) ?_
    (paired_witnesses u left right prior separate)
  · intro g x
    exact LinearMap.congr_fun (action_π E p (allowed_good E p (B).prime (B).good) g) x
  · intro i q hr
    exact (B).contains ((earlierPrimes_mem u left right q).mpr
      ⟨i, ((prior i).ramified_iff q).mp hr⟩)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.inertia_unit
#print axioms ECPoints.Conductor.HaarFinite.paired_observation
