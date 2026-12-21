import Bridge.PrimeFamily
import Bridge.PrimeCoherent

/-!
# The same trace at every occurrence of a given precision

Fix the normalization at the first silent site. The trace depends only
on the support, prime, site, and precision. Different frames, bases and
characters use the same functionals at a common precision.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7800

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)

open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open scoped Topology
attribute [local instance] factInterp
open Matrix Selmer.SwitchRing SwitchRing.Frame ResidualRows ContinuousFibre ArithDual

open NorthBridge
open KummerControl Normalize Duality

variable {s : Set Nat.Primes} {p : Nat.Primes} (hp : p ∈ s)
  (M : Marks s) [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {J ι : Type} [CommRing J] [StarRing J] [Fintype ι] [DecidableEq ι]
  {m : ℕ} (n : ℕ) (C : Cyclo.Data J (ZMod p) p.val) (hm : 0 < m)
  (a : GKS (supQ s) →* Matrix Two Two J)
  (ν : GKS (supQ s) →* Switches ι p.val)
  (d : GKS (supQ s) →* J)
  (Q : FixedDiagram (sites NorthBridge.point M) (𝓝) (fun _ => 𝓝) (reduce a (C.fJ m)) ν)
  (G : Diagram (sites NorthBridge.point M) (action a C.ρ) (𝓝) (fun _ => 𝓝))
  {E : Type} [AddCommGroup E] [Module C.order E]
  {geom : GKS (supQ s) →* AddMonoid.End E}
  (D : C.Geometric geom (𝓝) Two) (u : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, u (a g *ᵥ x) = D.action g (u x))
  (bound : m ≤ (p.val-1)*(n+1)) (ha : HasDet a d)
  {l : s → ℕ}
  (Y : ∀ v, ComputedSite C hm a ν d Q G D u act v (l v))
  (extra : 0 < l ⟨p,hp⟩) (odd : 2 < p.val)
  (det : ∀ g, coeff C D.prime bound (powerCharacter hp (n+1) g) = C.fJ m (d g))
  (silent : (G.pos M.q₀).u0 = ⊥)

local notation "k" => ZMod p
local notation "A" => sites NorthBridge.point M
local notation "χ" => smallChar C d


local notation "W" => powerCharacter hp (n+1)

variable [Fintype s] {t : Type} [Fintype t] [DecidableEq t]
  (b : Basis t (ZMod p) (GlobalSelmer G))


local notation "τ" => normalized hp NorthBridge.point M odd M.q₀ n

/-- Simultaneous kernel and cokernel identities at the coherent trace. -/
def Presented : Prop :=
  Simultaneous (inertia := discarded s) C hm ν (C.prime D.prime D.size) D.prime bound (τ)
        (WeilTower.Family.charts Y) (D.frameAt_compatible u a act) (WeilTower.Family.places Y)
        b (NorthBridge.retained M)

include extra silent ha det in
theorem present :
    (2 ≤ m → Injective (specialize (ι := ι) (C.reduced_root m))) ∧
      Presented hp M n C hm a ν d Q G D u act bound Y odd b := by
  obtain ⟨H,L,I,h,_⟩ := frame_cohomology NorthBridge.point hp M C hm a ν d Q G D u act
    bound ha Y extra odd det M.q₀ silent
  let z := generator hp NorthBridge.point M odd M.q₀ n
  have nz : C.residue hm (coeff C D.prime bound ((τ).inv M.q₀ z)) ≠ 0 := by
    unfold z
    rw [normalized_one,map_one,map_one]
    exact one_ne_zero
  exact Frame.family C hm ν (C.prime D.prime D.size) D.prime bound ha (τ)
    (WeilTower.Family.charts Y) (D.frameAt_compatible u a act) (WeilTower.Family.places Y)
    b (NorthBridge.retained M) (NorthBridge.cover s) odd det M.q₀ silent h M.q₀ z nz

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.present
