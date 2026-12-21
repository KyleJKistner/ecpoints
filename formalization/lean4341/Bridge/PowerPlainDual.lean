import Bridge.PrimeTheorem

/-!
# Perfectness of the compact adjoint without a fixed-vector hypothesis

In the original argument fixed vectors vanish to obtain surjectivity
of H² restriction. The compact adjoint is already perfect before that
step. Retain this conclusion for arbitrary symplectic planes and any
positive complexes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500

namespace ECPoints.Global.Prime
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (Orbit)
open Function Module Procyclic SylowPower
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization
open Detection (pi fieldEquiv)
open scoped Topology
attribute [local instance] factInterp
open Arithmetic (Bottom supQ includePlaces)

variable (e : Embeddings) {p : Nat.Primes}
  {s t : Set Nat.Primes}
local notation "k" => ZMod p
local notation "T" => supQ t
local notation "S" => supQ s
local notation "R" => GKS S
variable {Q : Type} [Group Q] [Finite Q] (φ : GKS (supQ s) →* Q) (P : Sylow p Q)
  (lc : IsLocallyConstant φ) (sur : Surjective φ)
  (hp : p ∈ s)
  (hχ : φ.ker ≤ (character hp).ker)
  (M : Marks s)
local notation "X" => Q ⧸ (P : Subgroup Q)
local notation "χ" => character hp

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) (GKS (supQ s)) V}
  (G : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] {f : Translation.Form (ZMod p) V}
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = character hp g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)
variable [Fintype s]
  {w : GKS (supQ s) →* (ZMod p)ˣ} (C : ScalarCounts p w)
  (odd : 2 < p.val) (fin : s.Finite) (dim : finrank (ZMod p) V = 2)

include lc sur hχ pair C odd fin dim in
theorem compact_quotient [Fintype X] (hw : φ.ker ≤ w.ker) (hm : φ.ker ≤ μ.ker) :
    Bijective (compactCup G sim) := by
  let : Nonempty s := ⟨M.q₀⟩
  let := MulAction.compHom X φ
  let J := auxiliary φ P G lc
  let t := scale φ P sim
  have pt := raw e φ P lc sur hp hχ M G sim B pair odd fin hm dim
  have zero := local_zero φ P G lc (fun v => v.val) (fun v => Curve.atPrime p v.val)
    (fun v => agree e hp v.val) hm hχ
  have h := perfect_of_balance J (fun v => v.val) (fun v => Curve.atPrime p v.val)
    (fun v => agree e hp v.val) (Diagonal.perfect X B) t (Diagonal.agrees X B f pair)
    (globalConditions hp) (localConditions e hp) (invariant e hp odd) (global_sum e hp odd) C
    (scalar_exact e hp odd M) (invariant_injective e hp odd) (degree_sum hp) zero pt
    (C.permute_balance lc sur hw P hm)
  let D := Diagonal.retract X B f pair (unit P) (μ := μ)
  exact Split.bijective G J sim t D.i D.r D.a D.j D.ri D.aj D.ia D.rj h.1

include pair C odd fin dim in
theorem compact_counts : Bijective (compactCup G sim) := by
  let N := μ.ker ⊓ (χ).ker ⊓ w.ker
  have ho : IsOpen (N : Set (R)) := by
    have m := ((IsLocallyConstant.iff_eventually_eq _).mpr G.act) {1}
    have h := ((IsLocallyConstant.iff_eventually_eq _).mpr (quotientTate_lc S (Detection.away hp))) {1}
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
  exact compact_quotient e q P₀ hq (QuotientGroup.mk'_surjective N) hp hc M G sim B pair C
    odd fin dim hw hm

include pair dim odd in
theorem compact_plane : Bijective (compactCup G sim) :=
  compact_counts e hp M G sim B pair
    (Procyclic.Defect.scalarCounts_tate S (Detection.away hp) odd
      (Detection.support_finite Bottom (Set.toFinite _)))
    odd (Set.toFinite _) dim

end ECPoints.Global.Prime

#print axioms ECPoints.Global.Prime.compact_plane
