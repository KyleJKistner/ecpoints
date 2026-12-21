import Bridge.NorthQuotient
import Bridge.PrimeSites
import Selmer.AllPlaces

/-!
# All rational places for the quotient unramified outside a chosen support

The omitted subgroups are the actual images of inertia via North's local
embeddings. Their closed normal closure is exactly the quotient kernel.
At a retained prime use the entire local group on both sides of the square.
No finiteness, representation or auxiliary image hypothesis is needed here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 6000
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL
open Function Filter Topology
open Selmer

variable (s : Set Nat.Primes)

/-- The image of inertia in the absolute group for one prime outside the support. -/
def discarded (q : {q : Nat.Primes // q ∉ s}) : Subgroup North.GQ :=
  (North.inertia q.val).map (North.loc q.val)

theorem discarded_le (q : {q : Nat.Primes // q ∉ s}) : discarded s q ≤ (π s).ker := by
  rintro _ ⟨j,hj,rfl⟩
  exact (π s).mem_ker.mpr (π_inertia q.val q.property j hj)

/-- The kernel is generated topologically and normally by these chosen inertia images. -/
theorem discarded_closure :
    (Subgroup.normalClosure (⋃ q, (discarded s q : Set North.GQ))).topologicalClosure =
      (π s).ker := by
  let D := Subgroup.normalClosure (⋃ q, (discarded s q : Set North.GQ))
  have : D.topologicalClosure.Normal := Subgroup.is_normal_topologicalClosure D
  apply le_antisymm
  · refine D.topologicalClosure_minimal (Subgroup.normalClosure_le_normal ?_) ?_
    · exact Set.iUnion_subset fun q => discarded_le s q
    · exact isClosed_eq (π_continuous s) continuous_const
  · apply (ker_le_iff _ D.isClosed_topologicalClosure).mpr
    intro q hq j hj
    apply D.le_topologicalClosure
    apply Subgroup.subset_normalClosure
    exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,j,hj,rfl⟩

theorem cover : AllPlaces.Cover (π s) (𝓝) (𝓝) (discarded s) where
  onto := π_surjective s
  cont _ := (π_continuous s).continuousAt
  final U h := isOpen_iff_mem_nhds.mp
    ((π_quotient s).isOpen_preimage.mp (isOpen_iff_mem_nhds.mpr h))
  killed := discarded_le s
  dense a ha U hU := by
    rw [← discarded_closure s] at ha
    obtain ⟨b,hb,h⟩ := mem_closure_iff_nhds.mp ha U hU
    exact ⟨b,h,hb⟩

variable {s}

theorem loc_square (s : Set Nat.Primes) (q : Nat.Primes) (j : North.GLoc q) :
    π s (North.loc q j) = Prime.loc point s q j :=
  π_via s q j

/-- All retained local maps are the identity on the actual local group. -/
def retained (M : Prime.Marks s) :
    AllPlaces.Retained (Prime.sites point M) (fun _ => 𝓝) (π s) (𝓝) :=
  AllPlaces.Retained.same (fun v => North.loc v.val)
    (fun v _ => (North.continuous_loc v.val).continuousAt)
    (fun v j => loc_square s v.val j)

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.discarded_closure
#print axioms ECPoints.Global.NorthBridge.cover
#print axioms ECPoints.Global.NorthBridge.retained
