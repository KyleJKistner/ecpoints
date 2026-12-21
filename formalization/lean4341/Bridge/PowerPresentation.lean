import Bridge.PowerFrame

/-!
# A single higher-order matrix at the coherent arithmetic trace

Fix the normalization at the first silent site. The trace depends only
on the support, prime, site, and precision. Different frames, bases and
characters use the same functionals at a common precision.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 7800

namespace ECPoints.Global.Prime.Power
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

open ECPoints.PrimePowerSwitch

variable {s : Set Nat.Primes} {p : Nat.Primes} (hp : p ∈ s)
  (M : Marks s) [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {J ι : Type} [CommRing J] [StarRing J] [Fintype ι] [DecidableEq ι]
  [IsDomain J] {m z N : ℕ} [NeZero N] (n : ℕ) (C : Cyclo.Data J (ZMod p) N) (hm : 0 < m)
  (a : GKS (supQ s) →* Matrix Two Two J)
  (ν : GKS (supQ s) →* Switches ι N)
  (d : GKS (supQ s) →* J)
  (Q : FixedDiagram (sites NorthBridge.point M) (𝓝) (fun _ => 𝓝) (reduce a (C.fJ m)) ν)
  (G : Diagram (sites NorthBridge.point M) (action a C.ρ) (𝓝) (fun _ => 𝓝))
  {E : Type} [AddCommGroup E] [Module C.order E]
  {geom : GKS (supQ s) →* AddMonoid.End E}
  (D : Points C p.val z geom (𝓝)) (u : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, u (a g *ᵥ x) = D.action g (u x))
  (bound : m ≤ N.totient*(n+1)) (ha : HasDet a d)
  {l : s → ℕ}
  (Y : ∀ v, PowerSite C hm a ν d Q G D u act v (l v))
  (extra : 0 < l ⟨p,hp⟩) (odd : 2 < p.val)
  (det : ∀ g, traceScalar C D.prime D.order D.primitive bound (powerCharacter hp (n+1) g) = C.fJ m (d g))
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
  SimultaneousPower (inertia := discarded s) C hm ν (digits_surjective C D.prime D.order D.size) D.prime D.order D.primitive bound (τ)
        (WeilTower.Family.charts Y) (D.frameAt_compatible u a act) (WeilTower.Family.places Y)
        b (NorthBridge.retained M)

include extra silent ha det in
theorem present :
    (p.val^z < m → Injective (specialize (ι := ι) (C.reduced_root m))) ∧
      Presented hp M n C hm a ν d Q G D u act bound Y odd b := by
  obtain ⟨H,L,I,h,_⟩ := frame_cohomology NorthBridge.point hp M C hm a ν d Q G D u act
    bound ha Y extra odd det M.q₀ silent
  let z := generator hp NorthBridge.point M odd M.q₀ n
  have nz : C.residue hm (traceScalar C D.prime D.order D.primitive bound ((τ).inv M.q₀ z)) ≠ 0 := by
    unfold z
    rw [normalized_one,map_one,map_one]
    exact one_ne_zero
  exact frame_family C hm ν (digits_surjective C D.prime D.order D.size) D.prime D.order D.primitive bound ha (τ)
    (WeilTower.Family.charts Y) (D.frameAt_compatible u a act) (WeilTower.Family.places Y)
    b (NorthBridge.retained M) (NorthBridge.cover s) odd det M.q₀ silent h M.q₀ z nz

end ECPoints.Global.Prime.Power

#print axioms ECPoints.Global.Prime.Power.present
