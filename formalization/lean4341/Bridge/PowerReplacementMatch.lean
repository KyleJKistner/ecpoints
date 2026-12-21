import Bridge.PowerReplacementAgree

/-!
# Sitewise hypotheses for the marked rank bound

At a selected prime the prescribed direction fixes inertia. Outside
the selected primes, compare inertia to the base character. Supply
only the labels at selected sites and I, and match the remaining
base labels at active and bad places.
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

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)
variable (I : Finset Nat.Primes)
open Assignment (Inputs)
variable (c : A.Core)

theorem direction_dvd (i : Fin m) : orderOf (c.2 i).val ∣ (A.place c i).val - 1 := by
  rw [(c.2 i).property]
  exact ((A.panel i).spec ((A.panel i).dummy (c.1 i,c.2 i,1))).2

def factorAt (i : Fin m) :=
  D.factor (A.place c i) (c.2 i).val (A.direction_dvd c i)

theorem seed_product :
    (A.skeleton D c).seed = A.base.seed * ∏ i, A.factorAt D c i := rfl

theorem inertia_selected (i : Fin m) (g : GLoc (A.place c i)) (hg : g ∈ inertia (A.place c i)) :
    (A.skeleton D c).seed (North.loc (A.place c i) g) =
      (A.factorAt D c i) (North.loc (A.place c i) g) :=
  (A.skeleton D c).inertia_at i g hg

theorem inertia_elsewhere {v : Nat.Primes} (hv : v ∉ Set.range (A.place c))
    (g : GLoc v) (hg : g ∈ inertia v) :
    (A.skeleton D c).seed (North.loc v g) = A.base.seed (North.loc v g) :=
  (A.skeleton D c).inertia_off hv g hg

theorem active_set :
    active E p (A.skeleton D c).seed = active E p A.base.seed ∪ Set.range (A.place c) := by
  ext v
  by_cases hs : v ∈ Set.range (A.place c)
  · obtain ⟨i,rfl⟩ := hs
    exact iff_of_true ((A.skeleton D c).active_at i) (.inr ⟨i,rfl⟩)
  · rw [Set.mem_union,or_iff_left hs]
    exact (A.skeleton D c).active_off hs

variable (z : A.Values I c) (α : GQ →* Sampling.Cyclic p (d+1))

structure SiteMatch : Prop where
  lc : IsLocallyConstant α
  selected : ∀ i, ∀ g ∈ inertia (A.place c i),
    α (North.loc (A.place c i) g) = (A.factorAt D c i) (North.loc (A.place c i) g)
  elsewhere : ∀ v ∉ Set.range (A.place c), bad E p v ∨ 0 < width E p v →
    ∀ g ∈ inertia v, α (North.loc v g) = A.base.seed (North.loc v g)
  values : ∀ v : ↥(A.sites I c), α (Frob v.val) = z v
  remaining : ∀ v (h : v ∈ active E p A.base.seed ∨ bad E p v), v ∉ I →
    α (Frob v) = A.base.label ⟨v,A.base.covers v h⟩

namespace SiteMatch
variable {A D I c z α} (h : A.SiteMatch D I c z α)
include h

theorem agrees : (A.atSites D I c z).Agrees α := by
  apply Assignment.agrees_of_inertia _ _ h.lc
  · intro v hv g hg
    by_cases hs : v ∈ Set.range (A.place c)
    · obtain ⟨i,rfl⟩ := hs
      exact (h.selected i g hg).trans (A.inertia_selected D c i g hg).symm
    · exact (h.elsewhere v hs hv g hg).trans (A.inertia_elsewhere D c hs g hg).symm
  · intro v hv
    by_cases hz : v ∈ A.sites I c
    · exact (h.values ⟨v,hz⟩).trans (A.atSites_value D I c z _ hz).symm
    · have hv' : v ∉ I ∧ v ∉ Set.range (A.place c) :=
        not_or.mp (mt (A.mem_sites I c v).mpr hz)
      have hb : v ∈ active E p A.base.seed ∨ bad E p v :=
        hv.imp_left ((A.skeleton D c).active_off hv'.2).mp
      exact (h.remaining v hb hv'.1).trans
        (A.atSites_old D I c z _ (A.base.covers v hb) hv'.1).symm

theorem active_eq : active E p α = active E p A.base.seed ∪ Set.range (A.place c) :=
  h.agrees.active_eq.trans (A.active_set D c)

theorem space_eq (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    (A.atSites D I c z).space ∅ = Higher.tupleSel E p d (decoded p d α) :=
  h.agrees.intrinsic odd hi

theorem rank_eq (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    A.markedRank D I ⟨c,z⟩ = finrank (ZMod p) (Higher.tupleSel E p d (decoded p d α)) := by
  change finrank (ZMod p) ((A.atSites D I c z).space ∅) = _
  rw [h.space_eq odd hi]

end SiteMatch
end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.active_set
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.SiteMatch.agrees
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.SiteMatch.rank_eq
