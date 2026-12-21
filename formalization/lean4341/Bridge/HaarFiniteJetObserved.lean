import Bridge.HaarFiniteJetBaseAction

/-!
# Old scalar from the observed residue values

Only the signed reductions of the earlier characters enter this scalar.
The new direction and all unused positions have zero constant term.
At an isolated inertia element the scalar is one plus a nonzero residue
multiple of the associated variable.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6300
set_option maxErrors 7

namespace ECPoints.Conductor.HaarFinite

open Selmer Selmer.SwitchRing TrivSqZeroExt DualNumber
open scoped Classical

variable {k : Type} {R G Λ J d T : Type*}
  [Field k] [CommRing R] [Algebra k R]
  [Group G] [Group Λ] [Fintype J] [Fintype T] {n : ℕ} [NeZero n]
  {ν : G →* Selmer.SwitchRing.Switches J n}
  (D : JetTest k R d ν) (u : T ↪ J) (x : T → R)
  (active : ∀ i, (D.t (u i)).fst = x i)
  (absent : ∀ j ∉ Set.range u, (D.t j).fst = 0)
  (r : G →* Λ) (obs : Λ →* Multiplicative (T → k))
  (read : ∀ g i, (obs (r g)).toAdd i = ((ν g).toAdd (u i)).val)

include active absent read in
theorem oldScalar_product (g : G) :
    D.oldScalar g = ∏ i, (1 + algebraMap k R ((obs (r g)).toAdd i) * x i) := by
  let φ := (fstHom R R R).toRingHom
  change φ («prefix» D.t D.sq D.order (ν g)) = _
  rw [prefix_apply, map_prod, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map u))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, map_one, map_nsmul, nsmul_eq_mul, read, map_natCast]
    change 1 + _ * (D.t (u i)).fst = _
    rw [active]
  · intro j _ hj
    have hn : j ∉ Set.range u := by
      rintro ⟨i, rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [map_add, map_one, map_nsmul]
    have hz : φ (D.t j) = 0 := absent j hn
    rw [hz, smul_zero, add_zero]

include active absent read in
theorem oldScalar_trivial (g : G) (hg : obs (r g) = 1) : D.oldScalar g = 1 := by
  rw [oldScalar_product D u x active absent r obs read, hg]
  simp

include active absent read in
theorem oldScalar_isolated (g : G) (i : T) (hg : ∀ j, j ≠ i → (obs (r g)).toAdd j = 0) :
    D.oldScalar g = 1 + algebraMap k R ((obs (r g)).toAdd i) * x i := by
  rw [oldScalar_product D u x active absent r obs read, Finset.prod_eq_single_of_mem i
    (Finset.mem_univ _)]
  intro j _ hj
  rw [hg j hj, map_zero, zero_mul, add_zero]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.oldScalar_product
#print axioms ECPoints.Conductor.HaarFinite.oldScalar_trivial
#print axioms ECPoints.Conductor.HaarFinite.oldScalar_isolated
