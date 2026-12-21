import Bridge.PowerMarkedTest
import Bridge.PowerReplacementSilentSite

/-!
# Using the first silent interval for every cell in a cover

An anchor identifies the first silent interval at one mark in a cell.
The comparison uses the actual projected Frobenius readings. The
probability of unrepresented good marks may be controlled separately
from the analytic endpoint estimates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℝ → ℕ)

open ECPoints.PowerLocal.Conditioning

open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ConductorBands.SilentBand
variable (S : PrimeSet) (hb : ∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ S : PrimeSet))
    (C : Subgroup G) (M : ℕ) (δ : ℝ)

namespace SilentCover
variable {E p k odd ℓ X} (A : SilentCover E p k odd ℓ X)

structure Placed : Prop where
  cap : MultiplicityLE A.cell M
  split : ∀ i, ((A.J i).model (A.y i) odd).tests F (T X) ({p} ∪ S)
  size : ∀ i, ((A.J i).model (A.y i) odd).fits
  kind : ∀ i, (A.P i).sub = C
  anchored : ∀ i, (A.P i).Anchored (A.y i) odd hG S X

def gap (φ : ↥(MarkedSpace G X)) : Prop :=
  GoodSample E p S odd hG k ℓ δ C X φ ∧ ¬∃ i, A.cell i φ

def observed (ε : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  SiteSuccess E p S odd hG k ℓ C δ ε X φ ∧ ∃ i, A.cell i φ

include hb in
theorem tests_of_placement (u : A.Placed hG F T S C M) (ε : ℝ) :
    A.Tests F T ({p} ∪ S) (slack p k S) M (A.observed hG S C δ ε) ε := by
  refine ⟨u.cap,u.split,u.size,fun _ h => h.2,?_⟩
  intro i x h
  apply (A.live i).site_small hG S hb (u.anchored i) δ ε x
  rw [u.kind i]
  exact h.1

theorem failure [Fintype ↥(MarkedSpace G X)] (ε : ℝ) :
    prob (fun φ => ¬A.observed hG S C δ ε φ) ≤
      prob (fun φ => ¬SiteSuccess E p S odd hG k ℓ C δ ε X φ) + prob (A.gap hG S C δ) := by
  apply Tame.prob_cover
  intro φ h
  by_cases b : SiteSuccess E p S odd hG k ℓ C δ ε X φ
  · exact Or.inr ⟨b.choose,fun found => h ⟨b,found⟩⟩
  · exact Or.inl b

end SilentCover

def Placement : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∃ A : SilentCover E p k odd ℓ X,
    A.Placed hG F T S C M ∧ prob (A.gap hG S C δ) < η

include hb in
theorem silent_of_sites
    (place : Placement E p k odd hG ℓ F T S C M δ)
    (tv : ∀ ε : ℝ, 0 < ε → Tame.rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬SiteSuccess E p S odd hG k ℓ C δ ε X φ)) :
    SilentTests E p k odd ℓ F T ({p} ∪ S) M := by
  intro ε he
  have h := half_pos he
  refine ⟨slack p k S,?_⟩
  have psmall := (tv ε he).eventually (gt_mem_nhds h)
  filter_upwards [psmall,place (ε/2) h] with X hx hp
  obtain ⟨A,u,hg⟩ := hp
  let := (markedSpace_finite (Patching.marked_kw p odd hG) X).fintype
  refine ⟨A, A.observed hG S C δ ε, ?_, A.tests_of_placement hG F T S hb C M δ u ε⟩
  refine (A.failure hG S C δ ε).trans_lt ?_
  exact (add_lt_add hx hg).trans_eq (add_halves ε)

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.SilentCover.tests_of_placement
#print axioms ECPoints.Conductor.Primitive.silent_of_sites
