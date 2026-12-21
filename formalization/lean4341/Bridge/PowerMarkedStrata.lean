import Bridge.PowerMarkedRank
import Bridge.PowerResampleStrata

/-!
# Effective-prime arrays on the marked conductor sample

Fitting a marked sample only requires local comparisons and a mass
bound. Neither the distribution nor the rank of any new global
realization is a hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)

include odd hi in
theorem site_rank (s : RankStratum E p k) (c : s.A.Core) (z : s.A.Values s.I c)
    (φ : MarkedExt G) (h : s.A.SiteMatch s.D s.I c z (ℓ.comp φ.1)) :
    rankOfMark E p k ℓ φ = (s.model F T).height c z := by
  rw [rankOfMark,profileDim,subgroup E p k odd _ (marked_lc p k ℓ φ)]
  exact (h.rank_eq odd hi).symm

structure ArrayTable where
  ι : Type
  [finite : Fintype ι]
  w : ι → ℚ
  pos : ∀ i, 0 ≤ w i
  s : ι → RankStratum E p k
  rows : ∀ d, Fibre ((RankStratum.joint F T w pos s).L d)
  R : MarkedExt G → Prop
  mark : Before rows → ↥(MarkedSpace G X)
  keep : Fits (old rows) mark (unitMass (MarkedSpace G X))
  screen : ∀ x, ¬R (mark x).val →
    ¬(s x.1.1).A.screen (s x.1.1).B F T x.1.2.1
  matchAt : ∀ x, ¬R (mark x).val →
    (s x.1.1).A.SiteMatch (s x.1.1).D (s x.1.1).I x.1.2
      ((rows x.1).read x.2) (ℓ.comp (mark x).val.val)

attribute [instance] ArrayTable.finite

namespace ArrayTable
variable {E p k ℓ X F T} (A : ArrayTable E p k ℓ X F T)

def model := RankStratum.joint F T A.w A.pos A.s

def plan : Plan A.model (unitMass (MarkedSpace G X))
    (fun φ => rankOfMark E p k ℓ φ.val) (fun φ => A.R φ.val) where
  rows := A.rows
  mark := A.mark
  fits := A.keep
  ok x hx := ⟨A.screen x hx,
    (site_rank E p k odd hi ℓ F T (A.s x.1.1) x.1.2 _ _ (A.matchAt x hx)).le⟩

def error :=
  uniformProb (MarkedSpace G X) A.R +
    ((1 - ∑ x, old A.rows x + bill A.rows A.model.b : ℚ) : ℝ)

variable (S : Finset Nat.Primes) (covers : ∀ q, ECPoints.Global.NorthBridge.MarkedData.bad E p q → q ∈ S)

def counted {C : ℚ} {ε : ℝ} (ht : ∀ i, (A.s i).tests F T S)
    (hf : ∀ i, (A.s i).fits) (hn : ∑ i, A.w i * (A.s i).weight ≤ C)
    (he : A.error < ε) : MarkedRankPlan E p k ℓ X 2 (13/2*C) ε where
  model := A.model
  R := A.R
  plan := A.plan odd hi
  budget := RankStratum.budget F T odd hi S covers A.w A.pos A.s ht hf hn
  loss := he

end ArrayTable
end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.site_rank
#print axioms ECPoints.Conductor.Primitive.ArrayTable.counted
