import Bridge.PowerReplacementMatch

/-!
# Recovering the marked row from the actual character

Within a given array, the active set identifies the selected prime in
each band. The fixed generator then recovers its projected direction,
and the Frobenius evaluations recover every recorded label. Distinct
selected cores cannot describe the same observed character.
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

namespace ArrayData.SiteMatch
variable {A : ArrayData E p d m} {D : Orientation} {I J : Finset Nat.Primes}
  {c c' : A.Core} {z : A.Values I c} {w : A.Values J c'}
  {α : GQ →* Sampling.Cyclic p (d+1)}
  (h : A.SiteMatch D I c z α) (k : A.SiteMatch D J c' w α)

include h k in
theorem primes_eq : c.1 = c'.1 := by
  funext i
  have hv : A.place c i ∈ active E p α := by
    rw [h.active_eq]
    exact .inr ⟨i,rfl⟩
  rw [k.active_eq] at hv
  obtain ⟨j,e⟩ := hv.resolve_left (fun e => A.outside_base c i (A.base.covers _ (.inl e)))
  have hij : i = j := by
    by_contra ne
    apply Finset.disjoint_left.mp (A.disjoint i j ne)
      (show A.place c i ∈ (A.panel i).band.primes from (Finset.mem_filter.mp (c.1 i).property).1)
    rw [← e]
    exact (Finset.mem_filter.mp (c'.1 j).property).1
  subst j
  exact Subtype.ext e.symm

include h k in
theorem core_eq : c = c' := by
  obtain ⟨q,b⟩ := c
  obtain ⟨q',b'⟩ := c'
  have e : q = q' := h.primes_eq k
  subst q'
  refine Prod.ext rfl (funext fun i => Subtype.ext ?_)
  obtain ⟨g,hg,eq⟩ := North.cycl₁_onto_inertia (q i).val (D.gen (q i).val)
  have he := (h.selected i g hg).symm.trans (k.selected i g hg)
  change D.direct (q i).val (b i).val (A.direction_dvd (q,b) i) (North.cycl₁ (q i).val (North.loc (q i).val g)) =
    D.direct (q i).val (b' i).val (A.direction_dvd (q,b') i) (North.cycl₁ (q i).val (North.loc (q i).val g)) at he
  rw [eq] at he
  exact (D.direct_apply _ _ (A.direction_dvd (q,b) i)).symm.trans
    (he.trans (D.direct_apply _ _ (A.direction_dvd (q,b') i)))

include h in
theorem marked_eq {u : A.Values I c'} (k' : A.SiteMatch D I c' u α) :
    (⟨c,z⟩ : A.Marked I) = ⟨c',u⟩ := by
  have e := h.core_eq k'
  subst c'
  exact congrArg (Sigma.mk c) (funext fun q => (h.values q).symm.trans (k'.values q))

end ArrayData.SiteMatch
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.SiteMatch.primes_eq
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.SiteMatch.core_eq
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.SiteMatch.marked_eq
