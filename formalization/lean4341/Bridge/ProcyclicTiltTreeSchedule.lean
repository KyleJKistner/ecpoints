import Bridge.ProcyclicTiltTreeJump
import Bridge.ProcyclicTiltTreePrefix
import Bridge.PowerLocalNext

/-!
# A common exterior record makes every prefix subspace measurable
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL North
open Module
open scoped ECPoints.Tate
set_option synthInstance.maxHeartbeats 275000

variable {Ω : Type} {p : Nat.Primes} {d m : ℕ}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {α : Ω → North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}

/-- A fibre of the original record. The seed is the entire unselected
character. At the fixed sites only the total of selected contributions
has to be fixed, though individual evaluations may be fixed too. -/
structure Ordered (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d m : ℕ)
    (α : Ω → North.GQ →* Multiplicative (ZMod (p.val^(d+1)))) where
  schedule : ∀ x, Schedule p d (α x) (Fin m)
  fixed : Set Nat.Primes
  valid : ∀ x, (schedule x).Selection E fixed
  seed : ∀ x y, (schedule x).seed = (schedule y).seed
  exterior : ∀ x y, ∀ q ∈ fixed, (schedule x).evaluation q = (schedule y).evaluation q

namespace Ordered
variable (R : Ordered E p d m α)
local notation "S₁" => R.schedule

def disclosed (x : Ω) (i : Fin m) := ((S₁) x).factor i
def mask (k : ℕ) (x : Ω) := ((S₁) x).remaining {i | i.val < k}
def space (k : ℕ) (x : Ω) := stage E p d (α x) (R.mask k x)
def height (k : ℕ) (x : Ω) := finrank (ZMod p) (R.space k x)

theorem mask_first (x : Ω) : R.mask 0 x = Set.range ((S₁) x).place := by
  simp [mask,Schedule.remaining]

theorem mask_last (x : Ω) : R.mask m x = ∅ := by
  ext q
  simp [mask,Schedule.remaining]

theorem final_space (x : Ω) : R.space m x = stage E p d (α x) ∅ := by
  rw [space,mask_last]

theorem before (x : Ω) (i : Fin m) :
    R.mask i.val x = ((S₁) x).remaining (Set.Iio i) := rfl

theorem after_eq (x : Ω) (i : Fin m) :
    R.mask (i.val+1) x = ((S₁) x).remaining (Set.Iic i) := by
  have e : {j : Fin m | j.val < i.val + 1} = Set.Iic i := by
    ext j
    exact Nat.lt_succ_iff
  rw [mask,e]

theorem old_mask (x : Ω) (i : Fin m) :
    R.mask i.val x = insert (((S₁) x).place i) (R.mask (i.val+1) x) := by
  rw [before,after_eq,Schedule.remaining_step]

theorem p_out (x : Ω) (k : ℕ) : p ∉ R.mask k x := by
  rintro ⟨j,_,hj⟩
  exact (R.valid x).outside j ((R.valid x).old _ (.inl hj))

theorem current_out (x : Ω) (i : Fin m) :
    ((S₁) x).place i ∉ R.mask (i.val+1) x := by
  rw [after_eq,Schedule.mem_remaining]
  simp

variable [Fintype Ω] (hp : 3 ≤ p.val)

include hp in
theorem fixed_space {x y : Ω} {k : ℕ} (hy : y ∈ slice R.disclosed k x) :
    R.space k y = R.space k x := by
  have low : IsLowerSet {i : Fin m | i.val < k} := fun _ _ h1 h2 => Nat.lt_of_le_of_lt h1 h2
  exact ((S₁) y).same_stage ((S₁) x) (R.valid y) (R.valid x) hp (R.seed y x) low
    ((mem_slice R.disclosed).mp hy) (R.exterior y x)

include hp in
theorem heights_known : Known R.disclosed R.height := by
  intro k _ x y hy
  rw [height,height,R.fixed_space hp hy]

end Ordered

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.old_mask
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.final_space
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.fixed_space
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.heights_known
