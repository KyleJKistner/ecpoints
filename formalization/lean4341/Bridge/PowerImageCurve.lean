import Bridge.PowerImage
import Bridge.PowerPlainDual
import Bridge.PowerLocalPairing

/-!
# The full image test for the rational representation of E[p]

Only the plane dimension and the Weil similitude enter the compact
pairing. Neither irreducibility nor the vanishing of global fixed
vectors is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 180000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global ECPoints.Global.NorthBridge
open Function Selmer.ScalarRealization.Compact
open ECPoints.Curve
open Selmer Primitive Bar Boundary ContinuousFibre ArithDual ResidualRows FibreSubgroup
open scoped Classical Matrix Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s : Set Nat.Primes} (hs : Allowed E p s) (hp : p ∈ s) (M : Prime.Marks s)
local notation "b₀" => coordinates p
local notation "f" => volume p (b₀)
local notation "A" => Prime.sites point M
local notation "R" => action E p hs
local notation "G" => diagram E p hs M
local notation "H" => Prime.globalConditions hp
local notation "Z" => cycles (R) (𝓝)
local notation "sim" => action_sim E p hs (b₀) hp

local notation "K" => Prime.localConditions point hp
local notation "O" => fun _ => 𝓝

variable [Fintype s] (odd : 3 ≤ p.val)
local notation "I" => Prime.invariant point hp odd
local notation "t" => ScalarRealization.Data.ofLocal (A) (H) (K) (Diagram.loc (G)) (I)
  (Prime.global_sum point hp odd)
local notation "L" => Polar.allLoc (G)
local notation "B" => Support.atPair (G) («f» := f) (sim) (K) (I)

include M hp odd in
theorem test_image (x : ∀ v, HAt (A) (R) (O) v) :
    x ∈ LinearMap.range (L) ↔ ∀ y, ∑ v, (B) v (x v) ((L) y v) = 0 := by
  have perf := Prime.compact_plane point hp M (G) («f» := f) (sim)
    (duality p (b₀)) (fun _ _ => rfl) odd (action_dim p)
  have detect (z : (A).Top (ZMod p)) :=
    scalar_kernel (z := z) (H) (K) (Diagram.loc (G)) (I) (Prime.global_sum point hp odd)
      (scalar_CD (H) (Prime.bound_cd hp odd (Set.toFinite s))) (Prime.scalar_exact point hp odd M)
  exact Polar.attainable (G) («f» := f) (sim) (H) (K) (I) (Prime.global_sum point hp odd)
    (traced_injective (G) (t).base_descends («f» := f) (sim) detect perf.1) x

omit [Fintype s] in
include M hp odd in
theorem test_pair (v : s) : Injective ((B) v) := by
  intro x y h
  have tate := site_tate (G) (fun v => v.val) (fun v => atPrime p v.val)
    (fun v => Prime.agree point hp v.val)
    (duality p (b₀)) («f» := f) (sim) (fun _ _ => rfl) (K)
  exact tate v (LinearMap.ext fun z =>
    Prime.invariant_injective point hp odd v (LinearMap.congr_fun h z))

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.test_image
#print axioms ECPoints.PowerLocal.test_pair
