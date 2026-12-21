import Bridge.Twist
import PowerCertificate

/-!
# Prime-power signed tuple presentations on rational elliptic curves

Keep the residue prime p distinct from the character order p^(a+1).
The coefficient model, the action on tuples and the twisted frame are
constructed here. The conditional local and global tests are in ForFrame.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
namespace ECPoints.Tate
open OAI.NumberTheory.RankCircuits.XL North
open Selmer KummerPreimage Primitive
open ECPoints.PrimePowerSwitch
open Filter WeierstrassCurve Additive
open scoped Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ)
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "nS" => p.val^(a+1)

theorem at_power (χ : Additive GQ →+ Fin nS)
    (ψ : ι → Additive GQ →+ Fin nS)
    (lc : LC₁ (𝓝) (fun g => χ (ofMul g)))
    {m r : ℕ} (hm : 0 < m) (h : m ≤ Nat.totient nS * r) :
    let M := Coef.standard p.val a
    let D := data E p
    letI := tupleOrder M.C D (show nS = p.val^(a+1) from rfl) M.primitive (Geom E)
    PointPresentation M.C hm D (show nS = p.val^(a+1) from rfl)
      M.primitive M.complete (character p) χ ψ lc h
      (tupleOrder_spec M.C D (show nS = p.val^(a+1) from rfl) M.primitive) ∧
    CheckedPresentation M.C hm D (show nS = p.val^(a+1) from rfl)
      M.primitive M.complete (character p) χ ψ lc h
      (tupleOrder_spec M.C D (show nS = p.val^(a+1) from rfl) M.primitive) := by
  let M := Coef.standard p.val a
  exact ⟨norm_family_at_power M.C hm (data E p) (show nS = p.val^(a+1) from rfl)
      M.primitive M.complete (character p) χ ψ lc h (levels E p),
    norm_family_at_power_finite M.C hm (data E p) (show nS = p.val^(a+1) from rfl)
      M.primitive M.complete (character p) χ ψ lc h (levels E p)⟩

end ECPoints.Tate
#print axioms ECPoints.Tate.at_power
