import Bridge.PrimeRank
import Bridge.PrimeCanonical
import Selmer.FrameInput

/-!
# Arithmetic duality in a two-column diagram

A comparison, a silent place, and the lower bounds built into the
archive's computed sites suffice. Only the free local rank above p
needs to be positive. At the other sites its size need not be fixed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 7800

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open scoped Topology
attribute [local instance] factInterp
open OAI.NumberTheory.Transcendence.Modularity.Def (SESUpgrade)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (D)
open Selmer.SwitchRing.Frame ResidualRows ContinuousFibre ArithDual


variable (e : Embeddings) {s : Set Nat.Primes} {p : Nat.Primes} (hp : p ∈ s)
  (M : Marks s) [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {μ : Representation (ZMod p) (GKS (supQ s)) (Two → ZMod p)}
  (G : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
  (sim : ∀ g x y, (form (ZMod p)).pair (μ g x) (μ g y) =
    character hp g * (form (ZMod p)).pair x y)
  (odd : 2 < p.val)
local notation "k" => ZMod p
local notation "A" => sites e M
local notation "V" => Two → k

omit [TrivialStar (ZMod p)] in
include sim in
theorem local_scale (v : s) (g : GQp v.val) (x y : V) :
    (form k).pair (μ ((A).loc v g) x) (μ ((A).loc v g) y) =
    ((Curve.atPrime p v.val).w g).val * (form k).pair x y := by
  rw [sim]
  exact congrArg (fun a => a * (form k).pair x y) (agree e hp v.val g)

include G sim odd in
theorem column_rank (v : s) :
    finrank k (HAt (A) μ (fun _ => 𝓝) v) =
      2 * (finrank k (LinearMap.ker (FibreSubgroup.principal (μ.comp ((A).loc v)))) +
        if p = v.val then 1 else 0) :=
  plane_rank p v.val (μ.comp ((A).loc v)) (G.action v) (local_scale e hp M sim v) odd

variable {l : s → ℕ}
  (rank : ∀ v, finrank (ZMod p) (LinearMap.ker
    (FibreSubgroup.principal (μ.comp ((sites e M).loc v)))) + l v ≤
    finrank (ZMod p) (positiveAt G v))
  (extra : 0 < l ⟨p,hp⟩)

include sim odd rank extra in
theorem column_dims (v : s) :
    finrank k (HAt (A) μ (fun _ => 𝓝) v) ≤ 2 * finrank k (positiveAt G v) := by
  rw [column_rank e hp M G sim odd v]
  refine Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add_left ?_ _) (rank v))
  by_cases h : p = v.val
  · rw [ite_eq_left h]
    have hv : (⟨p,hp⟩ : s) = v := Subtype.ext h
    exact hv ▸ extra
  · rw [ite_eq_right h]
    exact Nat.zero_le _

variable [Fintype s]
  (compare : ∀ v, LocalComparison (G.pos v))
  (v₀ : s) (silent : (G.pos v₀).u0 = ⊥)

include compare silent rank extra in
theorem column_cohomology :
    Cohomology G (f := form k) sim (globalConditions hp) (localConditions e hp)
      (invariant e hp odd) :=
  cohomology e hp M G sim (dual p) (dual_apply p) odd (columns_dim p)
    (fixed_of_silent G compare v₀ silent) (column_dims e hp M G sim odd rank extra)

include compare silent rank extra odd in
theorem with_character {χ : GKS (supQ s) →* k}
    (eq : χ = character hp)
    (scale : ∀ g x y, (form k).pair (μ g x) (μ g y) = χ g * (form k).pair x y) :
    ∃ (H : Conditions χ (𝓝))
      (L : ∀ v, Conditions (χ.comp ((A).loc v)) (𝓝))
      (I : ∀ v, (L v).H2 →ₗ[k] k),
      Cohomology G (f := form k) scale H L I ∧
      Injective (LinearMap.pi fun v => ScalarRealization.res ((A).loc v) H (L v) (G.loc v)) := by
  subst χ
  exact ⟨globalConditions hp,localConditions e hp,invariant e hp odd,
    column_cohomology e hp M G scale odd rank extra compare v₀ silent,
    trace_injective hp e M odd⟩

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.column_cohomology
#print axioms ECPoints.Global.Prime.with_character
