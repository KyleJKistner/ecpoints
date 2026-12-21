import Bridge.HaarFiniteExcludeTransfer

/-!
# Tame labels recover the full inertia image

The reduction away from a finite set preserves the actual cyclic subgroup
at every remaining prime, including the trivial subgroup at absent primes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Function Filter
open scoped Classical Topology

attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}

theorem inertia_eq_zpowers_read (p q : Nat.Primes) (hq : q ≠ p)
    (hG : IsPGroup p.val G) (f : GQ →* G) (lc : IsLocallyConstant f) :
    (inertia q).map (f.comp (loc q)) = Subgroup.zpowers (read f q) := by
  obtain ⟨u,hu,_⟩ := TameCycl.factor p q hq hG f lc
  have e := hu (lift q) (lift_mem q)
  rw [lift_apply] at e
  rw [read, ← e, ← primeHom_range_eq_zpowers q u]
  apply le_antisymm
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨_,hu i hi⟩
  · rintro _ ⟨a,rfl⟩
    obtain ⟨i,hi,he⟩ := North.cycl₁_onto_inertia q a
    refine ⟨i,hi,?_⟩
    rw [← he]
    exact (hu i hi).symm

variable (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

def markedCoordinates (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (φ : ↥(MarkedSpace G X)) : Coordinates p (level p hG) G X :=
  (allEquiv p hp hG X).symm (removeMark p hp hG φ)

theorem realize_marked (φ : ↥(MarkedSpace G X)) :
    realize (markedCoordinates p hp hG φ) = removeMark p hp hG φ :=
  (allEquiv p hp hG X).apply_symm_apply _

theorem marked_reduced_inertia (φ : ↥(MarkedSpace G X)) {q : Nat.Primes}
    (hq : q ∉ ({p} ∪ T : PrimeSet)) :
    Marked.inertiaImage (galEquiv φ.val) q =
      Subgroup.zpowers (Split.value (reduced T (markedCoordinates p hp hG φ)) q) := by
  have h : q ≠ p := fun e => hq (Finset.mem_union_left _ (Finset.mem_singleton.mpr e))
  rw [marked_inertiaImage_eq, reduced_read T _ hq, realize_marked]
  exact inertia_eq_zpowers_read p q h hG _ (removeMark p hp hG φ).property.1

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.inertia_eq_zpowers_read
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_reduced_inertia
