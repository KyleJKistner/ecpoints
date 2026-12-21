import Bridge.NorthSelmer
import Bridge.PrimeTheorem
import Bridge.PrimeCanonical

/-!
# Global duality on the actual residual Kummer diagram

This is the untwisted diagram of E[p]. Irreducibility rules out global
fixed vectors. Each local Kummer image has half the local H¹ dimension.
The diagram uses the same local maps and scalar invariants as the
higher trace and its Selmer group is the one in the arithmetic library.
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
local notation "G" => diagram E p hs M
local notation "I" => Prime.invariant point hp
local notation "H" => Prime.globalConditions hp
local notation "L" => Prime.localConditions point hp
local notation "μ" => action E p hs

theorem kummer_duality (odd : 2 < p.val) (hi : (Curve.residual E p).IsIrreducible) :
    Cohomology (G) (f := volume p b) (action_sim E p hs b hp) (H) (L) ((I) odd) :=
  Prime.cohomology point hp M (G) (f := volume p b) (action_sim E p hs b hp)
    (duality p b) (fun _ _ => rfl) odd (action_dim p) (action_fixed E p hs hi)
    (fun v => (diagram_half E p hs M odd v).le)

open SAV

theorem on_good_support (odd : 2 < p.val) (hi : (Curve.residual E p).IsIrreducible)
    (good : ∀ q ∉ s, Ramification.Good E q) :
    let h := allowed_good E p hp good
    Cohomology (diagram E p h M) (f := volume p b) (action_sim E p h b hp) (H) (L) ((I) odd) ∧
      Nonempty (GlobalSelmer (diagram E p h M) ≃+ (variety E).Sel ℚ p.val) :=
  ⟨kummer_duality E p _ hp M b odd hi,
    ⟨archiveEquiv E p _ M (outside_good E p hp good) odd⟩⟩

private def twoPrime : Nat.Primes := ⟨2,Nat.prime_two⟩

theorem good_support (odd : 2 < p.val) {t : Set Nat.Primes} (ht : t.Finite) :
    ∃ s : Set Nat.Primes, s.Finite ∧ t ⊆ s ∧ p ∈ s ∧ Nonempty (Prime.Marks s) ∧
      ∀ q ∉ s, Ramification.Good E q := by
  let B := {q | ¬Ramification.Good E q}
  have hf : B.Finite := eventually_cofinite.mp (good_cofinite E)
  let s := insert p (insert twoPrime (t ∪ B))
  have hp : p ∈ s := Set.mem_insert _ _
  have h₂ : twoPrime ∈ s := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have he : p ≠ twoPrime := fun e => (Nat.ne_of_gt odd) (congrArg Subtype.val e)
  refine ⟨s,((ht.union hf).insert twoPrime).insert p,fun q hq =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hq)),hp,
    ⟨⟨⟨p,hp⟩,⟨twoPrime,h₂⟩,fun eq => he (congrArg Subtype.val eq)⟩⟩,fun q hq => ?_⟩
  exact by_contra fun hn => hq
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr hn)))

/-- Any finite preliminary list can be retained. The support,
admissibility, local ranks and absence of fixed vectors are supplied
inside the theorem. -/
theorem exists_kummer_duality (odd : 2 < p.val)
    (hi : (Curve.residual E p).IsIrreducible) {t : Set Nat.Primes} (ht : t.Finite) :
    ∃ (s : Set Nat.Primes) (_ : Fintype s) (hp : p ∈ s)
      (M : Prime.Marks s) (h : Allowed E p s),
      t ⊆ s ∧ (∀ q ∉ s, Ramification.Good E q) ∧
      Cohomology (diagram E p h M) (f := volume p b) (action_sim E p h b hp)
        (Prime.globalConditions hp) (Prime.localConditions point hp)
        (Prime.invariant point hp odd) ∧
      Nonempty (GlobalSelmer (diagram E p h M) ≃+ (variety E).Sel ℚ p.val) := by
  obtain ⟨u,hu,ht',hp',⟨D⟩,good⟩ := good_support E p odd ht
  let := hu.fintype
  exact ⟨u,inferInstance,hp',D,allowed_good E p hp' good,ht',good,
    on_good_support E p hp' D b odd hi good⟩

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.kummer_duality
#print axioms ECPoints.Global.NorthBridge.exists_kummer_duality
