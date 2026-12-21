import Bridge.HaarFiniteLowerBand
import Bridge.PowerLocalScale
import Bridge.PowerLocalCyclicLabels

/-!
# Whole-conductor frequencies on the marked family

The statistic counts primes with the specified actual inertia image
and an arbitrary prime property. Its definition is independent of the
decomposition into local labels and the choice of a wild conductor.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Function Filter
open scoped Classical Topology

attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)

def inertiaLabels (S : PrimeSet) (C : Subgroup G) (test : Nat.Primes → Prop)
    (q : Nat.Primes) : Finset G :=
  (labels G S q).filter fun g => test q ∧ Subgroup.zpowers g = C

def inertiaCount (S : PrimeSet) (C : Subgroup G) (test : Nat.Primes → Prop)
    (φ : MarkedExt G) : ℝ :=
  (Nat.card {q : Nat.Primes // q ∉ S ∧ test q ∧
    Marked.inertiaImage (galEquiv φ) q = C} : ℝ)

include hp hG hC in
theorem inertiaCount_eq (φ : ↥(MarkedSpace G X)) (test P : Nat.Primes → Prop) :
    inertiaCount ({p} ∪ T) C (fun q => P q ∧ test q) φ.val =
      Extreme.allCount ({p} ∪ T) (fun _ => P)
        (fun _ => inertiaLabels ({p} ∪ T) C test) _
        (reduced T (markedCoordinates p hp hG φ)) := by
  let S := ({p} ∪ T : PrimeSet)
  let x := reduced T (markedCoordinates p hp hG φ)
  let s := (Split.support x).filter fun q =>
    P q ∧ Split.value x q ∈ inertiaLabels S C test q
  have he (q : Nat.Primes) :
      (q ∉ S ∧ (P q ∧ test q) ∧ Marked.inertiaImage (galEquiv φ.val) q = C) ↔ q ∈ s := by
    simp only [s,Finset.mem_filter,inertiaLabels]
    constructor
    · rintro ⟨hq,⟨hpq,ht⟩,heq⟩
      rw [marked_reduced_inertia p T hp hG φ hq] at heq
      have hs : q ∈ Split.support x := (Split.value_ne_one_iff x q).mp fun h =>
        CyclicLabels.test_one_false q hC test
          ⟨ht,(congrArg Subgroup.zpowers h).symm.trans heq⟩
      exact ⟨hs,hpq,Split.value_label x hs,ht,heq⟩
    · rintro ⟨hs,hpq,_,ht,heq⟩
      have hq := Split.outside x hs
      exact ⟨hq,⟨hpq,ht⟩,(marked_reduced_inertia p T hp hG φ hq).trans heq⟩
  rw [inertiaCount,Nat.card_congr (Equiv.subtypeEquivRight he),
    Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

theorem whole_inertia (φ : ↥(MarkedSpace G X)) (test : Nat.Primes → Prop)
    (hC : C ∈ cyclicSubgroups G) :
    inertiaCount ({p} ∪ T) C test φ.val =
      wholeCount ({p} ∪ T) (fun _ => inertiaLabels ({p} ∪ T) C test) _
        (reduced T (markedCoordinates p hp hG φ)) := by
  simpa only [true_and,wholeCount] using
    inertiaCount_eq p T hp hG hC φ test (fun _ => True)

include hp hG in
theorem marked_frequency [Nontrivial G] {I : ℝ → PrimeSet}
    (test : Nat.Primes → Prop) (hC : C ∈ cyclicSubgroups G) {γ : ℝ}
    (hi : ∀ᶠ Y in atTop, ∀ q, q ∈ I Y ↔ Central Y q ∧ scale Y < (q.val : ℝ))
    (hf : frequencyLimit (observedCount ({p} ∪ T) I
      (fun _ => inertiaLabels ({p} ∪ T) C test)) γ) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      δ ≤ |inertiaCount ({p} ∪ T) C test φ.val / scale X - γ|)) atTop (𝓝 0) := by
  apply Scale.replace p T hp hG (fun _ φ => inertiaCount ({p} ∪ T) C test φ.val)
  intro δ hd
  have hl := hf.whole hi (Eventually.of_forall fun _ _ => Finset.filter_subset _ _)
  simp_rw [whole_inertia p T hp hG _ test hC]
  exact marked_negligible p T hp hG (fun Y x => δ ≤
    |wholeCount ({p} ∪ T) (fun _ => inertiaLabels ({p} ∪ T) C test) Y x /
      scale Y - γ|) (hl δ hd)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.inertiaCount_eq
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_frequency
