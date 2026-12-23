import MRField.Release.QACornerConditions
import MRField.Cohomology

/-! Renormalization after choosing a lattice. The loss is at most the
known nonzero level minus one. The comparison cochains remain explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace QAInterp.LatticeDigits
open MRField MRChecks.Power
open scoped Classical
variable {R U M G : Type} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup M] [Group G] [TopologicalSpace G] {π : R}
    {D : AddMonoid.End M} (q : QACorner.Readings π U D)
    (α : DiscreteAction G M) (stable : α.stable D)

def Reduces (x z : G → U) (h : ℕ) : Prop :=
  ∃ w : ℕ → M, (∀ i, D (w (i+1)) = w i) ∧
    ∀ i g, q.value i (z g) = q.value (h+i) (x g) - α.boundary (w i) g

include stable in
theorem rescale (full : q.Complete) (sur : Function.Surjective D)
    {x : G → U} {h : ℕ} (bound : q.value h ∘ x ∈ α.boundaries) :
    ∃ z, Reduces q α x z h := by
  obtain ⟨v,hv⟩ := bound
  obtain ⟨s,hs⟩ := sur.hasRightInverse
  let w := fun i : ℕ => s^[i] v
  have step (i) : D (w (i+1)) = w i := by
    dsimp only [w]
    rw [Function.iterate_succ_apply']
    exact hs _
  let t (g : G) (i : ℕ) := q.value (h+i) (x g) - α.boundary (w i) g
  have zero (g : G) : t g 0 = 0 := sub_eq_zero.mpr (congrFun hv g).symm
  have down (g i) : D (t g (i+1)) = t g i := by
    dsimp only [t]
    rw [map_sub,← Nat.add_assoc,q.down,← α.boundary_map stable,step]
  choose z hz using fun g => full (t g) (zero g) (down g)
  exact ⟨z,w,step,fun i g => hz g i⟩

theorem reduced_boundary {x z : G → U} {h : ℕ} (r : Reduces q α x z h)
    (n : ℕ) (hz : q.value n ∘ z ∈ α.boundaries) :
    q.value (h+n) ∘ x ∈ α.boundaries := by
  obtain ⟨w,_,he⟩ := r
  rw [show q.value (h+n) ∘ x = q.value n ∘ z + α.boundary (w n) from
    funext fun g => (sub_eq_iff_eq_add.mp (he n g).symm)]
  exact α.boundaries.add_mem hz ⟨_,rfl⟩

include stable in
theorem primitive (full : q.Complete) (sur : Function.Surjective D)
    {x : G → U} {b : ℕ} (nz : q.value (b+1) ∘ x ∉ α.boundaries) :
    ∃ (h : ℕ) (z : G → U), h ≤ b ∧ Reduces q α x z h ∧ q.value 1 ∘ z ∉ α.boundaries := by
  have some : ∃ n : ℕ, q.value n ∘ x ∉ α.boundaries := ⟨b+1,nz⟩
  let m := Nat.find some
  have hm : q.value m ∘ x ∉ α.boundaries := Nat.find_spec some
  have le : m ≤ b+1 := Nat.find_min' some nz
  have pos : 0 < m := by
    by_contra! e
    rw [show m = 0 by omega,show q.value 0 ∘ x = 0 from funext fun g => q.zero _] at hm
    exact hm α.boundaries.zero_mem
  have prior : q.value (m-1) ∘ x ∈ α.boundaries := by
    by_contra h
    have : m ≤ m-1 := Nat.find_min' some h
    omega
  obtain ⟨z,r⟩ := rescale q α stable full sur prior
  refine ⟨m-1,z,by omega,r,fun h => hm ?_⟩
  simpa only [Nat.sub_add_cancel pos] using reduced_boundary q α r 1 h

theorem adjusted (x : G → U) (nz : q.value 1 ∘ x ∉ α.boundaries)
    (u : U) (T : G → U → U) (eq : ∀ g, q.value 2 (T g u) = α.act g (q.value 2 u)) :
    ∃ g, π • x g - T g u + u ∉ multiples π 2 U := by
  by_contra! all
  apply nz
  refine ⟨q.value 2 u,funext fun g => ?_⟩
  have e := (q.congr 2 (π • x g - T g u + u) 0).mpr (by rw [sub_zero]; exact all g)
  rw [map_add,map_sub,q.step,q.down,eq,map_zero] at e
  exact (sub_eq_zero.mp (by rw [DiscreteAction.boundary,sub_sub_eq_add_sub,add_sub_right_comm]; exact e)).symm

end QAInterp.LatticeDigits
#print axioms QAInterp.LatticeDigits.rescale
#print axioms QAInterp.LatticeDigits.reduced_boundary
#print axioms QAInterp.LatticeDigits.primitive
#print axioms QAInterp.LatticeDigits.adjusted
