import Bridge.PowerCellSlots

/-!
# Recovering every positive-width label from the recorded cell

The observation set can itself be computed from the sample. It is constant
on each matching cell because every positive-width position stays frozen.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
open FrobeniusAverage
namespace Sites

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (B : PrimeSet) (move : ℕ → Prop)

def retained (x : Sample G S Y) : PrimeSet :=
  S ∪ (Split.support x).filter fun q => MarkedData.width E p q ≠ 0

variable (X : ℝ) (x y : Sample G S Y)

theorem keep (hn : noCollision X x)
    (h : recordData (code E p k ℓ B move) X y = recordData (code E p k ℓ B move) X x)
    {q : Nat.Primes} (hs : q ∈ Split.support x) (hw : MarkedData.width E p q ≠ 0) :
    q ∈ Split.support y ∧ Split.value y q = Split.value x q := by
  obtain ⟨ho,hv,hi,_,hall⟩ := (recordData_iff _ X x y hn).mp h
  by_cases sel : Intervals.selected X q
  · obtain ⟨i,hidx,hq⟩ := sel
    have hx : i ∈ occupied X x := (mem_occupied X x).mpr ⟨hidx,q,hs,hq⟩
    have hy : i ∈ occupied X y := hi.symm ▸ hx
    obtain ⟨r,hr,ht⟩ := ((mem_occupied X y).mp hy).2
    have hk := hall ⟨i,hx⟩ r hr ht
    unfold label entry at hk
    rw [occupant_eq X x hn ⟨i,hx⟩ hs hq] at hk
    obtain ⟨rfl,hv'⟩ := Prod.mk.inj (frozen E p k ℓ B move (fun h' => hw h'.2) hk)
    exact ⟨hr,hv'⟩
  · have hout := (mem_outside X x).mpr ⟨hs,sel⟩
    exact ⟨((mem_outside X y).mp (ho.symm ▸ hout)).1,hv q hout⟩

theorem fixed (hn : noCollision X x)
    (h : recordData (code E p k ℓ B move) X y = recordData (code E p k ℓ B move) X x) :
    retained E p y = retained E p x := by
  have hy := ((recordData_iff _ X x y hn).mp h).2.2.2.1
  apply congrArg (S ∪ ·)
  ext q
  rw [Finset.mem_filter,Finset.mem_filter]
  exact ⟨fun e => ⟨(keep E p k ℓ B move X y x hy h.symm e.1 e.2).1,e.2⟩,
    fun e => ⟨(keep E p k ℓ B move X x y hn h e.1 e.2).1,e.2⟩⟩

theorem bound : (retained E p x).card ≤ S.card + x.1.val.primeFactors.card := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine (Finset.card_filter_le _ _).trans ?_
  exact Finset.card_le_card_of_injOn (fun v => v.val)
    (fun v hv => (Split.mem_support x v).mp hv) (fun _ _ _ _ e => Subtype.ext e)

end Sites
end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.Sites.fixed
