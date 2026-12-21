import Bridge.ProcyclicTiltTreeSchedule

/-!
# The masked rank increases exactly when no old class detects an active slot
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

namespace Ordered
variable (R : Ordered E p d m α)
local notation "S₁" => R.schedule

variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) (i : Fin m) (x : Ω)

def hit (i : Fin m) (x : Ω) := ((S₁) x).decision i
def zeroAt (i : Fin m) (x : Ω) (u : residualH1 E p) :=
  restrictAt E p (((S₁) x).place i) u = 0

include hp hi in
theorem effective_step (h : R.hit i x) :
    ((∀ u ∈ R.space i.val x, R.zeroAt i x u) ∧ rises R.height i x) ∨
    ((∃ u ∈ R.space i.val x, ¬ R.zeroAt i x u) ∧
      R.height i.val x = R.height (i.val+1) x + 1) := by
  have hq := (((S₁) x).decision_iff E hp i (((S₁) x).selected_active (R.valid x) i)).mp h
  unfold rises height space zeroAt
  rw [R.old_mask]
  exact masked_jump E p _ d (α x) (((S₁) x).constant) hp hi _
    (R.p_out x _) (R.current_out x i) hq ((R.valid x).narrow i)

include hp in
theorem miss_step (h : ¬ R.hit i x) : R.height i.val x = R.height (i.val+1) x := by
  unfold height space
  rw [R.before,R.after_eq,((S₁) x).unchanged (R.valid x) hp i h]

include hp hi

theorem moves : moving R.height i x ↔ R.hit i x := by
  constructor
  · exact fun n => of_not_not fun h => n (R.miss_step hp i x h).symm
  · intro h n
    rcases R.effective_step hp hi i x h with ⟨_,u⟩|⟨_,d⟩
    · unfold rises at u
      omega
    · omega

theorem delta (h : moving R.height i x) :
    rises R.height i x ∨ R.height i.val x = R.height (i.val+1) x + 1 :=
  (R.effective_step hp hi i x ((R.moves hp hi i x).mp h)).imp And.right And.right

theorem up_zero (h : R.hit i x) (u : rises R.height i x) :
    ∀ c ∈ R.space i.val x, R.zeroAt i x c := by
  rcases R.effective_step hp hi i x h with ⟨z,_⟩|⟨_,a⟩
  · exact z
  · unfold rises at u
    omega

end Ordered

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.effective_step
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.miss_step
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.moves
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.delta
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.up_zero
