import Bridge.PrimeFrame
import Bridge.ProcyclicNorth
import Selmer.FrameFamily

/-!
# Simultaneous family over the actual rational Galois groups

A single silent site, the extra rank at p and computed local charts
supply the arithmetic input. All duality, global and local dimension,
reciprocity, trace and outside-inertia conditions are discharged here.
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
  {m r : ℕ} (C : Cyclo.Data J (ZMod p) p.val) (hm : 0 < m)
  (a : GKS (supQ s) →* Matrix Two Two J)
  (ν : GKS (supQ s) →* Switches ι p.val)
  (d : GKS (supQ s) →* J)
  (Q : FixedDiagram (sites NorthBridge.point M) (𝓝) (fun _ => 𝓝) (reduce a (C.fJ m)) ν)
  (G : Diagram (sites NorthBridge.point M) (action a C.ρ) (𝓝) (fun _ => 𝓝))
  {E : Type} [AddCommGroup E] [Module C.order E]
  {geom : GKS (supQ s) →* AddMonoid.End E}
  (D : C.Geometric geom (𝓝) Two) (u : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, u (a g *ᵥ x) = D.action g (u x))
  (bound : m ≤ (p.val-1)*r) (ha : HasDet a d)
  {l : s → ℕ}
  (Y : ∀ v, ComputedSite C hm a ν d Q G D u act v (l v))
  (extra : 0 < l ⟨p,hp⟩) (odd : 2 < p.val)
  (det : ∀ g, coeff C D.prime bound (powerCharacter hp r g) = C.fJ m (d g))
  (v₀ : s) (silent : (G.pos v₀).u0 = ⊥)

local notation "k" => ZMod p
local notation "A" => sites NorthBridge.point M
local notation "χ" => smallChar C d


local notation "W" => powerCharacter hp r

variable [Fintype s] {t : Type} [Fintype t] [DecidableEq t]
  (b : Basis t (ZMod p) (GlobalSelmer G))

include Y extra odd det silent ha in
theorem rational_family (v : s) :
    (2 ≤ m → Injective (specialize (ι := ι) (C.reduced_root m))) ∧
    ∃ (z : MixedTrace.cycles ((W).comp ((A).loc v)) (𝓝))
      (T : MixedTrace.Data (A) (W) (𝓝) (fun _ => 𝓝)),
      T.inv v z = 1 ∧
      (∀ U : MixedTrace.Data (A) (W) (𝓝) (fun _ => 𝓝), U.inv v z = 1 → U = T) ∧
      (∀ w, Bijective (ArithInv.classInv T w)) ∧
      Simultaneous (inertia := discarded s) C hm ν (C.prime D.prime D.size) D.prime bound T
        (WeilTower.Family.charts Y) (D.frameAt_compatible u a act) (WeilTower.Family.places Y)
        b (NorthBridge.retained M) := by
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at bound; omega)
  obtain ⟨H,L,I,h,_⟩ := frame_cohomology NorthBridge.point hp M C hm a ν d Q G D u act
    bound ha Y extra odd det v₀ silent
  obtain ⟨z,T,one,unq,_,bij⟩ := trace_exists hp NorthBridge.point M hr odd v
  have nz : C.residue hm (coeff C D.prime bound (T.inv v z)) ≠ 0 := by
    rw [one,map_one,map_one]
    exact one_ne_zero
  have result := Frame.family C hm ν (C.prime D.prime D.size) D.prime bound ha T
    (WeilTower.Family.charts Y) (D.frameAt_compatible u a act) (WeilTower.Family.places Y)
    b (NorthBridge.retained M) (NorthBridge.cover s) odd det v₀ silent h v z nz
  exact ⟨result.1,z,T,one,unq,bij,result.2⟩

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.rational_family
