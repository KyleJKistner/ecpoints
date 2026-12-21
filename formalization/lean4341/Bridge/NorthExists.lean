import Bridge.NorthRealization

/-!
# Full-inertia families through any set of prescribed local data

The new baseline character need not equal the old one. It has the same
residual subgroup, and every specialization agrees with the old character
at the prescribed primes. The new inertia can be put in any requested
congruence class of the form 1 mod d.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer.SwitchRing.Frame.Arithmetic

open Selmer KummerPreimage Signed

open ResidualRows SwitchInput
namespace PrimeSwitch
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  {u : Set Nat.Primes} (hu : u.Finite)
  {ι : Type} [Fintype ι] [Nonempty ι] (odd : 2 < p.val)
  (hi : (Curve.residual E p).IsIrreducible)

include lc hu odd hi in
theorem realize (d : ℕ) (hd : 0 < d) :
    ∃ β : Additive North.GQ →+ Fin p.val, LC₁ (𝓝) (fun g => β (ofMul g)) ∧
      tupleSel E p β = tupleSel E p α ∧
      ∃ B : Pairs E p (retained p β E) ι, Uses β B ∧
        (∀ q ∈ u, ∀ j : North.GLoc q, ∀ e,
          changed β B e (ofMul (North.loc q j)) = α (ofMul (North.loc q j))) ∧
        (∀ q ∉ B.selected, ∀ j ∈ North.inertia q, ∀ e,
          changed β B e (ofMul (North.loc q j)) = α (ofMul (North.loc q j))) ∧
        ∀ q ∈ B.selected, q ∉ u ∧ q.val ≡ 1 [MOD d] := by
  obtain ⟨t,χ,ht,sub,hc,he⟩ := supported p α lc ((sites_finite p α lc E).union hu)
  have hp : p ∈ t := sub (Or.inl (Or.inl (Or.inl rfl)))
  have good : ∀ q ∉ t, Ramification.Good E q :=
    fun _ hn => by_contra fun h => hn (sub (Or.inl (Or.inl (Or.inr h))))
  obtain ⟨B,hB⟩ := Pairs.choose_zero E p ht hu odd hi d hd
    (fun _ : ι => 1) (fun _ => 1)
  have old : ∀ i, (B.first i).Vanishes t := fun i => (hB i).2.2.2.2.2.2.1
  refine ⟨B.start χ,B.start_lc χ hc,?_,B.restrictStart χ hp good,B.start_uses χ hp good,?_,?_,?_⟩
  · rw [← he]
    exact B.start_same χ hc ht hp good old odd (Classical.arbitrary _)
  · intro q hq j e
    rw [← he]
    exact B.start_at χ hp good old e (sub (Or.inr hq)) j
  · intro q hq j hj e
    rw [← he]
    exact B.start_inertia χ hp good e hq j hj
  · intro q hq
    change q ∈ B.selected at hq
    rcases hq with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨(hB i).2.2.1,(hB i).2.2.2.2.1⟩
    · exact ⟨(hB i).2.2.2.1,(hB i).2.2.2.2.2.1⟩

end PrimeSwitch
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.realize
