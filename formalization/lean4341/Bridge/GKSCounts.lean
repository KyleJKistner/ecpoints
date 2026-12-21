import Bridge.GKSRaw
import Bridge.CyclicExact

/-!
# Global duality on the rational restricted group from scalar Euler counts

All normalized local maps are the cyclic coordinates. The same proof
works for arbitrary positive conditions satisfying the rank bounds.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 8500

namespace ECPoints.Global.Arithmetic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (Orbit)
open Function Module Procyclic SylowPower
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization
open Detection (pi fieldEquiv)
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes}
  {s t : Set Nat.Primes}
local notation "k" => ZMod p
local notation "T" => supQ t
local notation "S" => supQ s
local notation "R" => GKS S
variable {Q : Type} [Group Q] [Finite Q] (φ : GKS (supQ s) →* Q) (P : Sylow p Q)
  (lc : IsLocallyConstant φ) (sur : Surjective φ)
  (hs : ∀ v ∉ supQ s, ¬v.resPrime.val ∣ p.val)
  (hχ : φ.ker ≤ (quotientTate (supQ s) p hs).ker)
  (M : Marks (supQ s))
local notation "X" => Q ⧸ (P : Subgroup Q)
local notation "χ" => quotientTate S p hs

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) (GKS (supQ s)) V}
  (G : Diagram (sites M) μ (𝓝) (fun _ => 𝓝))
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] {f : Translation.Form (ZMod p) V}
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = quotientTate (supQ s) p hs g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)
variable [Fintype (supQ s)]
  {w : GKS (supQ s) →* (ZMod p)ˣ} (C : ScalarCounts p w)
  (odd : 2 < p.val) (fin : s.Finite) (dim : finrank (ZMod p) V = 2)
  (silent : ∀ x, (∀ g, μ g x = x) → x = 0)
  (dims : ∀ v, finrank (ZMod p) (HAt (sites M) μ (fun _ => 𝓝) v) ≤
    2 * finrank (ZMod p) (positiveAt G v))

abbrev invariants (s : Set Nat.Primes) (p : Nat.Primes)
    (away : ∀ v ∉ supQ s, ¬v.resPrime.val ∣ p.val) (odd : 2 < p.val) :=
  fun v : supQ s => (Cyclic.coordinate (supQ s) away odd v).toLinearMap

omit [Finite V] [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
theorem scalar_exact :
    ScalarRealization.Compact.Exact (quotientConditions S hs) (localConditions S hs)
      (A := sites M) G.loc (invariants s p hs odd) := by
  intro y hy
  obtain ⟨a,ha⟩ := (Cyclic.localization_iff S hs odd y).mpr hy
  exact ⟨a,fun v => congrFun ha v⟩

include lc sur hχ pair C fin dim silent dims in
theorem by_quotient [Fintype X] (hw : φ.ker ≤ w.ker) (hm : φ.ker ≤ μ.ker) :
    Cohomology G sim (quotientConditions S hs) (localConditions S hs) (invariants s p hs odd) := by
  let : Nonempty S := ⟨M.q₀⟩
  exact SylowPower.cohomology φ P G lc (fun v => v.val.resPrime) (fun v => base p v.val)
    (fun v => agree hs v.val) sim B pair (quotientConditions S hs) (localConditions S hs)
    (invariants s p hs odd) C sur hw hm hχ (degree_sum hs) (Cyclic.global_sum S hs odd)
    (scalar_exact hs M G odd) (fun v => (Cyclic.coordinate S hs odd v).injective)
    (raw φ P lc sur hs hχ M G sim B pair odd fin hm dim) silent dims

include pair C fin dim silent dims in
theorem cohomology_of_counts :
    Cohomology G sim (quotientConditions S hs) (localConditions S hs) (invariants s p hs odd) := by
  let N := μ.ker ⊓ (χ).ker ⊓ w.ker
  have ho : IsOpen (N : Set (R)) := by
    have m := ((IsLocallyConstant.iff_eventually_eq _).mpr G.act) {1}
    have h := ((IsLocallyConstant.iff_eventually_eq _).mpr (quotientTate_lc S hs)) {1}
    exact (m.inter h).inter (C.lc {1})
  have := N.quotient_finite_of_isOpen ho
  let q := QuotientGroup.mk' N
  have hq := ScalarCounts.lc_mk N ho
  have eq : q.ker = N := QuotientGroup.ker_mk' _
  have hm : q.ker ≤ μ.ker := eq.le.trans (inf_le_left.trans inf_le_left)
  have hc : q.ker ≤ (χ).ker := eq.le.trans (inf_le_left.trans inf_le_right)
  have hw : q.ker ≤ w.ker := eq.le.trans inf_le_right
  let P₀ := Classical.arbitrary (Sylow p ((R) ⧸ N))
  let := Fintype.ofFinite (((R) ⧸ N) ⧸ (P₀ : Subgroup ((R) ⧸ N)))
  exact by_quotient q P₀ hq (QuotientGroup.mk'_surjective N) hs hc M G sim B pair C odd fin
    dim silent dims hw hm

end ECPoints.Global.Arithmetic

#print axioms ECPoints.Global.Arithmetic.cohomology_of_counts
