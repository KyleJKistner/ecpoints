import Bridge.PowerReplacementSilentBand
import Bridge.PowerLocalBoxSilentLaw

/-!
# The first silent fibre is a full prime and generator pair

The eligible prime condition uses the order of the full inertia
subgroup, even when it exceeds its image order in the cyclic quotient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {S : PrimeSet} {Y X : ℝ}
  {t : Tame.Sample G S Y} (A : Box.Silent X t (width E p) P.sub)

def First : Prop := ∀ q, q ∈ P.slots ↔ Box.interval X A.first.val q ∧ q ∉ S

namespace First
variable {P A} (hf : P.First A)

include hf in
theorem slot (u : P.Pair) :
    Box.interval X A.first.val u.1.val ∧ u.1.val ∉ S :=
  (hf _).mp (Finset.mem_filter.mp u.1.property).1

include hf in
theorem admissible {q : Nat.Primes} {g : G}
    (hp : (q,g) ∈ A.box.pairs A.first) :
    q ∈ P.primes ∧ Subgroup.zpowers g = P.sub := by
  obtain ⟨hi,hg,hw,hc⟩ := A.pairs_iff.mp hp
  change g ∈ Tame.labels G S q at hg
  have hs : q ∉ S := by
    intro e
    simp [Tame.labels,e] at hg
  rw [Tame.labels,ite_eq_right hs,tameInertiaElems,Finset.mem_filter] at hg
  have hd : Nat.card P.sub ∣ q.val-1 := by
    rw [← hc,Nat.card_zpowers]
    exact hg.2.2
  exact ⟨Finset.mem_filter.mpr ⟨(hf q).mpr ⟨hi,hs⟩,hw,hd⟩,hc⟩

include hf in
theorem eligible (u : P.Pair) :
    (u.1.val,u.2.val) ∈ A.box.pairs A.first := by
  have he := (Finset.mem_filter.mp u.1.property).2
  have hs := hf.slot u
  have hg := (P.info.mark_iff hs.2 he.2 u.2.val).mpr u.2.property
  exact A.pairs_iff.mpr ⟨hs.1,(Finset.mem_filter.mp hg).1,he.1,u.2.property⟩

def pairs (hf : P.First A) : ↥(A.box.pairs A.first) ≃ P.Pair where
  toFun z := (⟨z.val.1,(hf.admissible z.property).1⟩,⟨z.val.2,(hf.admissible z.property).2⟩)
  invFun u := ⟨(u.1.val,u.2.val),hf.eligible u⟩
  left_inv _ := rfl
  right_inv _ := rfl

def draw (hf : P.First A) : A.Fiber ≃ P.Pair :=
  (A.box.singleEquiv A.base A.first).symm.trans hf.pairs

theorem draw_prime (v : A.Fiber) : (hf.draw v).1.val = (A.pair v).1 := rfl

theorem draw_value (v : A.Fiber) : (hf.draw v).2.val = (A.pair v).2 := rfl

include hf in
theorem value (v : A.Fiber) {q : Nat.Primes} (hs : q ∈ P.slots) :
    PowerLocal.Split.value v.val q =
      if q = (hf.draw v).1.val then (hf.draw v).2.val else 1 := by
  by_cases h : q ∈ PowerLocal.Split.support v.val
  · have e := A.pair_eq v h ((hf q).mp hs).1
    rw [hf.draw_prime v,hf.draw_value v,e,ite_eq_left rfl]
  · have ne : q ≠ (hf.draw v).1.val := fun e => h (e.symm ▸ (A.pair_spec v).1)
    rw [PowerLocal.Split.value_off _ h,ite_eq_right ne]

include hf in
theorem elsewhere (v : A.Fiber) {q : Nat.Primes} (hs : q ∉ P.slots) :
    PowerLocal.Split.value v.val q = PowerLocal.Split.value t q := by
  have eq := A.box.value_fixed_test A.base A.first v (fun r => r ∉ P.slots)
    (fun z hz h => h (Finset.mem_filter.mp (hf.admissible hz).1).1) hs
  rwa [A.base_build] at eq

end First

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.First.draw
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.First.value
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.First.elsewhere
