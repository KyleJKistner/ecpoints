import Bridge.HaarFiniteSiteReading
import Bridge.PowerReplacementTame

/-!
# Removing one silent prime

Every eligible pair defines its full tame factor, including pairs
before the width condition. For a width-zero draw this factor accounts
for exactly the readings in the first interval.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.PowerLocal.Box.Silent
open ECPoints.Statement ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Conductor.HaarFinite.Tame ECPoints.PowerLocal.Replacement
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical Topology
variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet}
  {Y X : ℝ} {x : Sample G S Y} {w : Nat.Primes → ℕ} {C : Subgroup G}
  (A : Silent X x w C)

theorem label_data (z : A.Eligible) :
    z.val.1 ∉ S ∧ z.val.2 ≠ 1 ∧ orderOf z.val.2 ∣ z.val.1.val - 1 := by
  have hg := (mem_intervalPairs.mp z.property).2.1
  have hs : z.val.1 ∉ S := by
    intro e
    simp [labels,e] at hg
  rw [labels,ite_eq_right hs,tameInertiaElems,Finset.mem_filter] at hg
  exact ⟨hs,hg.2⟩

def piece (z : A.Eligible) : GQ →* G :=
  Orientation.conductor.factor z.val.1 z.val.2 (A.label_data z).2.2

def selected (y : A.Fiber) : GQ →* G := A.piece (A.equiv y).val

theorem selected_lc (y : A.Fiber) : IsLocallyConstant (A.selected y) :=
  Orientation.conductor.factor_lc _ _ _

theorem selected_away (y : A.Fiber) {q : Nat.Primes}
    (ne : q ≠ (A.pair y).1) (i : GLoc q) (hi : i ∈ inertia q) :
    A.selected y (North.loc q i) = 1 :=
  Orientation.conductor.away _ _ (A.label_data _).2.2 q ne i hi

theorem selected_read (y : A.Fiber) {q : Nat.Primes}
    (hq : interval X A.first.val q) :
    Tame.read (A.selected y) q = Split.value y.val q := by
  by_cases h : q ∈ Split.support y.val
  · have he := A.pair_eq y h hq
    have hr : Tame.read (A.selected y) (A.pair y).1 = (A.pair y).2 :=
      Orientation.read_factor _ _ _
    rwa [he] at hr
  · have he : q ≠ (A.pair y).1 := fun e => h (e.symm ▸ (A.pair_spec y).1)
    rw [Split.value_off _ h]
    exact A.selected_away y he _ (lift_mem q)

theorem selected_off (y : A.Fiber) {q : Nat.Primes} (hq : ¬ interval X A.first.val q) :
    Tame.read (A.selected y) q = 1 :=
  A.selected_away y (q := q) (fun e => hq (e.symm ▸ (A.pair_spec y).2.1)) _ (lift_mem q)

theorem fixed_outside (y : A.Fiber) {q : Nat.Primes} (hq : ¬ interval X A.first.val q) :
    Split.value y.val q = Split.value x q := by
  have e := A.box.value_fixed_test A.base A.first y (fun r => ¬ interval X A.first.val r)
    (fun z hz h => h (A.pairs_iff.mp hz).1) hq
  rwa [A.base_build] at e

theorem selected_excluded (y : A.Fiber) {q : Nat.Primes} (hs : q ∈ S)
    (i : GLoc q) (hi : i ∈ inertia q) : A.selected y (North.loc q i) = 1 :=
  A.selected_away y (q := q) (fun e => (A.label_data (A.equiv y).val).1 (e ▸ hs)) i hi

end ECPoints.PowerLocal.Box.Silent

#print axioms ECPoints.PowerLocal.Box.Silent.selected_read
#print axioms ECPoints.PowerLocal.Box.Silent.fixed_outside
