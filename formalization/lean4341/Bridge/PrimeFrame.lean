import Bridge.PrimeDiagram
import Selmer.FramePoints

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

variable (e : Embeddings) {s : Set Nat.Primes} {p : Nat.Primes} (hp : p ∈ s)
  (M : Marks s) [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {J ι : Type} [CommRing J] [StarRing J] [Fintype ι] [DecidableEq ι]
  {m r : ℕ} (C : Cyclo.Data J (ZMod p) p.val) (hm : 0 < m)
  (a : GKS (supQ s) →* Matrix Two Two J)
  (ν : GKS (supQ s) →* Switches ι p.val)
  (d : GKS (supQ s) →* J)
  (Q : FixedDiagram (sites e M) (𝓝) (fun _ => 𝓝) (reduce a (C.fJ m)) ν)
  (G : Diagram (sites e M) (action a C.ρ) (𝓝) (fun _ => 𝓝))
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
local notation "A" => sites e M
local notation "χ" => smallChar C d

omit [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
include hm det in
theorem residual_character : (χ) = character hp := by
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at bound; omega)
  exact MonoidHom.ext fun g =>
    (char_from_det C hm d D bound det g).symm.trans
      (reduce_power hp (reduction C hm D bound) hr g)

variable [Fintype s]

include Y extra odd det silent in
theorem frame_cohomology :
    ∃ (H : Conditions (χ) (𝓝))
      (L : ∀ v, Conditions ((χ).comp ((A).loc v)) (𝓝))
      (I : ∀ v, (L v).H2 →ₗ[k] k),
      Cohomology G (small_sim C hm ν (C.prime D.prime D.size) ha) H L I ∧
      Injective (LinearMap.pi fun v => ScalarRealization.res ((A).loc v) H (L v) (G.loc v)) :=
  with_character e hp M G odd (l := l) (fun v => (Y v).rank) extra
    (fun v => (Y v).chart.compare) v₀ silent
    (residual_character hp C hm d D bound det)
    (small_sim C hm ν (C.prime D.prime D.size) ha)

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.frame_cohomology
