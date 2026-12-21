import Bridge.NorthQuiet
import Bridge.NorthDuality

/-!
# A finite support with two silent sites and arithmetic duality

Choose both auxiliary primes outside any prescribed finite list.
Marking their zero conditions keeps the actual arithmetic Selmer group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology Curve ArithDual Boundary ResidualRows
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open scoped Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s : Set Nat.Primes} [Fintype s] (hs : Allowed E p s) (hp : p ∈ s)
  (M : Prime.Marks s) (b : Coordinates p)
  (W : Set Nat.Primes)
local notation "G" => markedDiagram E p hs M W
open SAV

theorem quiet_duality (odd : 2 < p.val) (hi : (Curve.residual E p).IsIrreducible)
    (hw : ∀ q ∈ W, Quiet E p q) :
    Cohomology (G) (f := volume p b) (action_sim E p hs b hp)
      (Prime.globalConditions hp) (Prime.localConditions point hp)
      (Prime.invariant point hp odd) :=
  Prime.cohomology point hp M (G) (f := volume p b) (action_sim E p hs b hp)
    (duality p b) (fun _ _ => rfl) odd (action_dim p) (action_fixed E p hs hi)
    (fun v => (marked_half E p hs M W hw odd v).le)

theorem support_duality (odd : 2 < p.val)
    (hi : (Curve.residual E p).IsIrreducible) {t : Set Nat.Primes} (ht : t.Finite)
    (n : ℕ) (hn : 0 < n) :
    ∃ (s : Set Nat.Primes) (_ : Fintype s) (hp : p ∈ s)
      (M : Prime.Marks s) (h : Allowed E p s),
      t ⊆ s ∧ (∀ q ∉ s, Ramification.Good E q) ∧
      (∀ q ∈ markedSet M, q ∉ t ∧ Quiet E p q ∧ q.val ≡ 1 [MOD n]) ∧
      let J := markedDiagram E p h M (markedSet M)
      (J.pos M.q₀).u0 = ⊥ ∧ (J.pos M.q₁).u0 = ⊥ ∧
      Cohomology J (f := volume p b) (action_sim E p h b hp)
        (Prime.globalConditions hp) (Prime.localConditions point hp)
        (Prime.invariant point hp odd) ∧
      Nonempty (GlobalSelmer J ≃+ (variety E).Sel ℚ p.val) := by
  obtain ⟨u,hu,htu,hpu,_,good⟩ := good_support E p odd ht
  obtain ⟨s,fin,hus,M,_,hq⟩ := append_quiet E p odd hi hu n hn
  have hp := hus hpu
  have g : ∀ q ∉ s, Ramification.Good E q := fun q a => good q (fun b => a (hus b))
  have h := allowed_good E p hp g
  have hw : ∀ q ∈ markedSet M, Quiet E p q := fun q a => (hq q a).2.1
  let := fin.fintype
  exact ⟨s,inferInstance,hp,M,h,htu.trans hus,g,
    fun q a => ⟨fun b => (hq q a).1 (htu b),(hq q a).2⟩,
    marked_zero E p h M _ M.q₀ (Or.inl rfl),marked_zero E p h M _ M.q₁ (Or.inr rfl),
    quiet_duality E p h hp M b _ odd hi hw,
    ⟨markedArchive E p h M _ hw (outside_good E p hp g) odd⟩⟩

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.quiet_duality
#print axioms ECPoints.Global.NorthBridge.support_duality
