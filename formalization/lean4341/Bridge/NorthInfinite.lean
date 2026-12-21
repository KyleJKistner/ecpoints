import Bridge.NorthFresh

/-!
# Infinitely many cyclic degree-p fields with point stability

Each field can be made split at one ramified prime from every field
on a finite exclusion list. The number of ramified primes stays fixed.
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

lemma Fresh.mono {F : Reduction.Fields} {v : Set Nat.Primes}
    (h : Fresh E p v d n F) (le : u ⊆ v) : Fresh E p u d n F := by
  obtain ⟨nf,gal,cyc,deg,same,split,a,spec,ram⟩ := h
  exact ⟨nf,gal,cyc,deg,same,fun q hq => split q (le hq),a,
    fun i => ⟨fun h => (spec i).1 (le h),(spec i).2⟩,ram⟩

include hn in
lemma Fresh.moves {F : Reduction.Fields} (h : Fresh E p u d n F) :
    ∃ q, ¬∀ j : North.GLoc q, North.loc q j ∈ F.fixingSubgroup := by
  obtain ⟨_,_,_,_,_,_,a,_,ram⟩ := h
  let i : Fin n := ⟨0,by omega⟩
  refine ⟨a i,fun all => (ram _).mpr ⟨i,rfl⟩ ?_⟩
  exact (Record.unram_iff_fix F _).mpr fun j _ => all j

include hu odd hi hz hd hn in
theorem infinite : {F | Fresh E p u d n F}.Infinite := by
  intro fin
  let S := {F | Fresh E p u d n F}
  have : Finite S := fin
  choose q spec using fun F : S => Fresh.moves E p hn F.property
  obtain ⟨F,hF⟩ := fresh E p (hu.union (Set.finite_range q)) odd hi hz hd hn
  let x : S := ⟨F,Fresh.mono E p hF Set.subset_union_left⟩
  obtain ⟨_,_,_,_,_,split,_⟩ := hF
  exact spec x (split (q x) (Or.inr ⟨x,rfl⟩))

end PrimeSwitch
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.PrimeSwitch.infinite
