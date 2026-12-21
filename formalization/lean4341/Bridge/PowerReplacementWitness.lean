import Bridge.PowerReplacementMatch

/-!
# Realizations of marked site data

Every allowed label row admits a matching surjective global character.
With all sites and their original values, the character of the core
row itself satisfies the same comparison.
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

variable (c : A.Core) (z : A.Values I c)

theorem sites_subset (hI : I ⊆ A.base.kept) :
    A.sites I c ⊆ (A.atSites D I c z).kept :=
  Finset.union_subset_union hI (Finset.Subset.refl _)

theorem realized_match (hI : I ⊆ A.base.kept)
    {q : Nat.Primes} {α : GQ →* Sampling.Cyclic p (d+1)}
    (R : Realized E p d (A.atSites D I c z).kept (A.atSites D I c z).label
      (A.atSites D I c z).seed q α) :
    A.SiteMatch D I c z α := by
  have fresh (v : Nat.Primes) (h : v ∈ (A.atSites D I c z).kept) : v ≠ q :=
    fun e => R.auxiliary.fresh (e ▸ h)
  refine ⟨R.lc,?_,?_,?_,?_⟩
  · intro i g hg
    have ne := fresh _ (A.sites_subset D I c z hI (A.selected_mem I c i))
    exact (R.inertia_same ne g hg).trans (A.inertia_selected D c i g hg)
  · intro v hv h g hg
    have ne : v ≠ q := by
      rintro rfl
      exact h.elim (fun hb => R.auxiliary.fresh ((A.atSites D I c z).covers _ (.inr hb)))
        (quiet_width E p R.auxiliary.quiet).not_gt
    exact (R.inertia_same ne g hg).trans (A.inertia_elsewhere D c hv g hg)
  · intro v
    have h := A.sites_subset D I c z hI v.property
    exact (R.frob_value ⟨v.val,h⟩).trans (A.atSites_value D I c z h v.property)
  · intro v h ne
    have hv : v ∈ (A.atSites D I c z).kept := Finset.mem_union_left _ (A.base.covers v h)
    exact (R.frob_value ⟨v,hv⟩).trans (A.atSites_old D I c z hv (A.base.covers v h) ne)

theorem exists_match (hI : I ⊆ A.base.kept)
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    ∃ α, A.SiteMatch D I c z α ∧ Function.Surjective α := by
  obtain ⟨_,α,R⟩ := (A.atSites D I c z).exists_realization odd hi
  exact ⟨α,A.realized_match D I c z hI R,R.onto⟩

def original : A.Values A.base.kept c :=
  fun v => (A.skeleton D c).seed (Frob v.val)

theorem original_match :
    A.SiteMatch D A.base.kept c (A.original D c) (A.skeleton D c).seed :=
  ⟨(A.skeleton D c).lc,A.inertia_selected D c,fun _ h _ => A.inertia_elsewhere D c h,
    fun _ => rfl,fun v h hn => (hn (A.base.covers v h)).elim⟩

theorem original_space (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    (A.atSites D A.base.kept c (A.original D c)).space ∅ =
      Higher.tupleSel E p d (decoded p d (A.skeleton D c).seed) :=
  (A.original_match D c).space_eq odd hi

theorem original_rank (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    A.markedRank D A.base.kept ⟨c,A.original D c⟩ =
      finrank (ZMod p) (Higher.tupleSel E p d (decoded p d (A.skeleton D c).seed)) :=
  (A.original_match D c).rank_eq odd hi

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.exists_match
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.original_space
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.original_rank
