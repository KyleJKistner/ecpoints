import Bridge.PowerReplacementSilentInertia

/-!
# Labels for a varying silent prime

On a projected core the unknown final labels are a fixed translation
of the vector contributed by the silent factor. Full lifts of all the
selected generators have no effect on these labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable (x : P.Draw y odd)
local notation "A₀" => RankStratum.A (J.model y odd)
local notation "R₀" => J.lift y odd
local notation "D₀" => Orientation.conductor
local notation "q₀" => Subtype.val (Prod.fst (Prod.snd x))

variable (c : (J.model y odd).A.Core)

def origin : (J.model y odd).A.Values (J.model y odd).A.base.kept c :=
  fun v => ((J.model y odd).A.skeleton D₀ c).seed (Frob v.val)

def shift (u : P.Pair) : (J.model y odd).A.Values (J.model y odd).A.base.kept c :=
  fun v => ℓ (P.pivot u (Frob v.val))

def result (u : P.Pair) : (J.model y odd).A.Values (J.model y odd).A.base.kept c :=
  origin (J := J) y odd c * P.shift y odd c u

theorem value (v : ↥((J.model y odd).A.sites (J.model y odd).A.base.kept (P.core y odd x))) :
    ℓ (P.assembled y odd x (Frob v.val)) = P.result y odd (P.core y odd x) x.2 v :=
  DFunLike.congr_fun (P.projected y odd x) _

theorem site_match :
    (J.model y odd).A.SiteMatch D₀ (J.model y odd).A.base.kept (P.core y odd x) (P.result y odd (P.core y odd x) x.2)
      (ℓ.comp (P.assembled y odd x)) := by
  refine ⟨(P.assembled_lc y odd x).comp ℓ,?_,?_,P.value y odd x,
    fun v h hn => (hn ((J.model y odd).A.base.covers v h)).elim⟩
  · intro i g hg
    exact (congrArg ℓ (P.at_slot y odd x i g hg)).trans
      (DFunLike.congr_fun ((R₀).projection D₀ ∅ (P.full y odd x) i) _)
  · intro v hv test g hg
    have ne : v ≠ x.2.1.val := by
      intro e
      subst v
      exact test.elim (P.good_at x.2) (P.width_zero x.2).not_gt
    exact congrArg ℓ (P.off y odd x hv ne g hg)

theorem rank (hi : (residual E p).IsIrreducible) :
    (J.model y odd).A.markedRank D₀ (J.model y odd).A.base.kept ⟨P.core y odd x,P.result y odd (P.core y odd x) x.2⟩ =
      finrank (ZMod p) (Higher.tupleSel E p d (decoded p d (ℓ.comp (P.assembled y odd x)))) :=
  (P.site_match y odd x).rank_eq odd hi

theorem result_eq_iff (u : P.Pair) (z : (J.model y odd).A.Values (J.model y odd).A.base.kept c) :
    P.result y odd c u = z ↔ P.shift y odd c u = (origin (J := J) y odd c)⁻¹ * z :=
  eq_inv_mul_iff_mul_eq.symm

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.site_match
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.rank
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.result_eq_iff
