import Bridge.PrimeDiagram
import Bridge.PrimeCoherent
import Bridge.ProcyclicNorth
import LocalPower

/-!
# The computed-site input for a geometric determinant frame

The reduction of the higher cyclotomic determinant is identified with
the residual character. The exact diagram, charts and coefficient
representation of the family theorem then meet its entire ordinary
cohomology hypothesis, including compact duality.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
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

open ECPoints.PrimePowerSwitch

variable (e : Embeddings) {s : Set Nat.Primes} {p : Nat.Primes} (hp : p ∈ s)
  (M : Marks s) [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {J ι : Type} [CommRing J] [StarRing J] [Fintype ι] [DecidableEq ι]
  [IsDomain J] {m r b n : ℕ} [NeZero n] (C : Cyclo.Data J (ZMod p) n) (hm : 0 < m)
  (a : GKS (supQ s) →* Matrix Two Two J)
  (ν : GKS (supQ s) →* Switches ι n)
  (d : GKS (supQ s) →* J)
  (Q : FixedDiagram (sites e M) (𝓝) (fun _ => 𝓝) (reduce a (C.fJ m)) ν)
  (G : Diagram (sites e M) (action a C.ρ) (𝓝) (fun _ => 𝓝))
  {E : Type} [AddCommGroup E] [Module C.order E]
  {geom : GKS (supQ s) →* AddMonoid.End E}
  (D : Points C p.val b geom (𝓝)) (u : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, u (a g *ᵥ x) = D.action g (u x))
  (bound : m ≤ n.totient*r) (ha : HasDet a d)
  {l : s → ℕ}
  (Y : ∀ v, PowerSite C hm a ν d Q G D u act v (l v))
  (extra : 0 < l ⟨p,hp⟩) (odd : 2 < p.val)
  (det : ∀ g, traceScalar C D.prime D.order D.primitive bound (powerCharacter hp r g) = C.fJ m (d g))
  (v₀ : s) (silent : (G.pos v₀).u0 = ⊥)

local notation "k" => ZMod p
local notation "A" => sites e M
local notation "χ" => smallChar C d

omit [StarRing (ZMod p)] [TrivialStar (ZMod p)] [NeZero n] in
include hm det in
theorem residual_character : (χ) = character hp := by
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at bound; omega)
  exact MonoidHom.ext fun g =>
    (small_from_det C hm d D.prime D.order D.primitive bound det g).symm.trans
      (reduce_power hp (traceReduction C hm D.prime D.order D.primitive bound) hr g)

variable [Fintype s]

include Y extra odd det silent in
theorem frame_cohomology :
    ∃ (H : Conditions (χ) (𝓝))
      (L : ∀ v, Conditions ((χ).comp ((A).loc v)) (𝓝))
      (I : ∀ v, (L v).H2 →ₗ[k] k),
      Cohomology G (small_sim C hm ν (digits_surjective C D.prime D.order D.size) ha) H L I ∧
      Injective (LinearMap.pi fun v => ScalarRealization.res ((A).loc v) H (L v) (G.loc v)) :=
  with_character e hp M G odd (l := l) (fun v => (Y v).rank) extra
    (fun v => (Y v).chart.compare) v₀ silent
    (residual_character hp C hm d D bound det)
    (small_sim C hm ν (digits_surjective C D.prime D.order D.size) ha)

end ECPoints.Global.Prime.Power

#print axioms ECPoints.Global.Prime.Power.frame_cohomology
