import Bridge.NorthFieldTest
import Bridge.NorthExists

/-!
# Stable fields with an exact ramification count

If the rational p-Selmer group vanishes, every specialization passes the
test. Take the first mark in each pair. The ramified primes are exactly
the chosen ones, all good and away from p. At any prescribed finite set
the entire decomposition group acts trivially.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer.SwitchRing.Frame.Arithmetic

open Selmer KummerPreimage Signed

open ResidualRows SwitchInput
namespace PrimeSwitch
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {u : Set Nat.Primes} (hu : u.Finite)
  (odd : 2 < p.val)
  (hi : (Curve.residual E p).IsIrreducible)
  (hz : Subsingleton ((variety E).Sel ℚ p.val))
  {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n)

/-- At each prime in u the whole decomposition group fixes the field.
There are exactly n ramified primes, all quiet and 1 modulo d. -/
def Fresh (u : Set Nat.Primes) (d n : ℕ) (F : Reduction.Fields) : Prop :=
  ∃ _ : NumberField F, IsGalois ℚ F ∧ IsCyclic Gal(F/ℚ) ∧ Module.finrank ℚ F = p.val ∧
    Preserved E F ∧
    (∀ q ∈ u, ∀ j : North.GLoc q, North.loc q j ∈ F.fixingSubgroup) ∧
    ∃ a : Fin n ↪ Nat.Primes, (∀ i, a i ∉ u ∧ Quiet E p (a i) ∧ (a i).val ≡ 1 [MOD d]) ∧
      ∀ q, ¬Unram F q ↔ q ∈ Set.range a

include hu odd hi hz hd hn in
theorem fresh : ∃ F, Fresh E p u d n F := by
  have : Fact (1 < n) := ⟨hn⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨β,hc,he,B,use,locs,off,spec⟩ :=
    realize E p 0 (fun _ => Filter.Eventually.of_forall fun _ => rfl) hu (ι := Fin n)
      odd hi d hd
  let i : Fin n := ⟨0,by omega⟩
  let a : Fin n ↪ Nat.Primes := ⟨fun k => (B.first k).q,B.first_inj⟩
  have hs : Subsingleton (residualSel E p) := (archiveSelmer E p odd).injective.subsingleton
  have h₀ : Module.finrank (ZMod p) (tupleSel E p β) = 0 := by
    rw [he,tupleSel_zero]
    exact Module.finrank_zero_of_subsingleton
  let F := extension β B 0
  have nf := numberField β B 0 hc
  refine ⟨F,nf,galois β B 0 hc,cyclic β B use 0 hc i,degree β B use 0 hc i,
    field_test_zero E p β hc odd B use h₀ 0,?_,a,?_,?_⟩
  · intro q hq j
    exact (fixing β B 0 hc _).mpr (locs q hq j 0)
  · intro j
    exact ⟨(spec _ (B.first_selected j)).1,B.first_quiet j,(spec _ (B.first_selected j)).2⟩
  · intro q
    rw [discriminant β B 0 hc,not_not]
    constructor
    · intro ram
      by_cases h : q ∈ B.selected
      · rcases h with ⟨j,hj⟩|⟨j,rfl⟩
        · exact ⟨j,hj⟩
        · exact ((second_ramifies β B use 0 j).mp ram rfl).elim
      · obtain ⟨j,hj,ne⟩ := (ramified_iff p _ q).mp ram
        exact (ne (off q h j hj 0)).elim
    · rintro ⟨j,rfl⟩
      apply (first_ramifies β B use 0 j).mpr
      intro heq
      have bad := congrArg (ZMod.finEquiv p) (show (0 : Fin p.val) = 1 from heq)
      rw [map_zero,map_one] at bad
      exact zero_ne_one bad

end PrimeSwitch
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.fresh
