import Selmer.PrimeAdvanceHistory
import Selmer.PrimeAdvanceMoments

/-!
# Adaptive searches on the original mixture of conductor boxes

For every pending history with a usable completion, the input is
a test of that history against a prime window. The conclusion bounds
failure on the original mixture. There is no factor for the number
of tests in front of the exceptional-field loss.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PrimeWindow
open Fintype Boxes Conductors
open scoped Classical

section Mixture
variable {B : Type} {I : B → Type} {X L : (t : B) → I t → Type}
  [Fintype B] [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  [∀ t i, Fintype (X t i)] [∀ t i, DecidableEq (L t i)] [∀ t i, Fintype (L t i)]
  (v : ∀ t i, X t i → L t i)

theorem outside_total {M : ℕ → Type} [∀ p, Fintype (M p)] {pool : Finset ℕ} {N : ℕ}
    {supp : Draw X → Finset ℕ} (E : Encoding M pool N supp)
    (pos : 0 < Conductors.count (marks M) pool N) :
    ∑ t, outsideMass (Conductors.count (marks M) pool N) X t ≤ 1 := by
  have h : card (Draw X) ≤ Conductors.count (marks M) pool N := by
    apply le_trans _ (E.count_by_support (supports pool N))
    exact card_le_of_injective (fun x => ⟨x,E.valid x⟩)
      (fun _ _ he => congrArg Subtype.val he)
  unfold outsideMass
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Nat.cast_sum]
  rw [← div_eq_mul_inv,← Fintype.card_sigma]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_pos.mpr pos).le

theorem mix (ρ : B → ℚ) (hρ : ∀ t, 0 ≤ ρ t) (total : ∑ t, ρ t ≤ 1)
    {E bad discard : Pair v → Prop} {cost : ℚ} (nn : 0 ≤ cost)
    (bound : ∀ t, (law (v t)).mass (fun z => E ⟨t,z⟩) ≤
      (law (v t)).mass (fun z => bad ⟨t,z⟩) + (law (v t)).mass (fun z => discard ⟨t,z⟩) + cost) :
    Support.mass (paired ρ v) E ≤
      Support.mass (paired ρ v) bad + Support.mass (paired ρ v) discard + cost := by
  change Repeats.boxMass ρ v E ≤ Repeats.boxMass ρ v bad + Repeats.boxMass ρ v discard + cost
  rw [Repeats.box_sum,Repeats.box_sum,Repeats.box_sum]
  apply le_trans _ (add_le_add le_rfl (mul_le_of_le_one_left nn total))
  rw [Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (bound t) (hρ t)

end Mixture

variable {U : Type} {good : ℕ → Prop}

set_option maxHeartbeats 1500000 in
/-- The search may change the position, prime window, test field, width
and target adaptively. The observations within each block are nested.
The additional discard term covers any other interruptions, including
repetitions if the search stops on them. -/
theorem adaptive (F : Support.BadFields U good) {m r D Q W : ℕ} {C : ℚ}
    (hm : 0 < m) (hr : 0 < r) (hD : 0 < D) (hQ : 0 < Q)
    (hC : 0 ≤ C) (hW : 0 < W) (A : ℚ)
    (d c J b b₀ l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ Ymin : ℕ, ∀ T ≥ T₀, ∀ Y₀ ≥ Ymin,
    ∀ {N : ℕ} {pool : Finset ℕ} {H : ℚ} {M : ℕ → Type} [∀ p, Fintype (M p)],
      Support.Admissible good pool → (∑ p ∈ pool, 1 / (p : ℚ)) ≤ A * T →
      Growth (marks M) pool N C H →
      (∀ p, Prime p → good p → marks M p ≤ W) → 0 < Conductors.count (marks M) pool N →
      ∀ {B : Type} {I : B → Type} {X L : (t : B) → I t → Type}
        [Fintype B] [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
        [∀ t i, Fintype (X t i)] [∀ t i, DecidableEq (L t i)] [∀ t i, Fintype (L t i)]
        (outside : B → Finset ℕ) (q : ∀ t i, X t i → ℕ) (v : ∀ t i, X t i → L t i)
        {Hist : B → Type} [∀ t, Fintype (Hist t)]
        (P : ∀ t, Trials.Search (Exposure.Outcome (v t)) (Hist t))
        (s n : ℕ) (target discard : Pair v → Prop),
      let supp := fun x : Draw X => primes outside q x Finset.univ
      let leftS := fun z : Pair v => supp (left v z)
      let rightS := fun z : Pair v => supp (right v z)
      let bad := fun z => Fails F T m r D Q d c J b b₀ l ε K Y₀ N (leftS z) (rightS z)
      let ρ := outsideMass (Conductors.count (marks M) pool N) X
      Encoding M pool N supp →
      (∀ t, (P t).Adapted s n) → (∀ t, Nested (P t) s n) →
      (∀ t, (P t).Covers s n (fun z => target ⟨t,z⟩)
        (fun z => bad ⟨t,z⟩ ∨ discard ⟨t,z⟩)) →
      (∀ t, ∀ i < s, ∀ j < n, ∀ x, ¬bad ⟨t,x⟩ → (P t).pending n i j x →
        ¬((P t).trial i j x).exceptional →
        Tested (v t) F T m r D Q d c J b b₀ Y₀ N (leftS ⟨t,x⟩) (rightS ⟨t,x⟩)
          (fun y => (P t).seen i j y = (P t).seen i j x) (fun y => ((P t).trial i j y).hit)) →
      Support.mass (paired ρ v) (fun z => bad z ∨ discard z ∨
        (target z ∧ ¬(P z.1).found s n z.2)) <
        ε + Support.mass (paired ρ v) discard + s * (1 - 1 / (2 * (D : ℚ))) ^ n := by
  obtain ⟨T₀,Ymin,h⟩ := every_exposure F hm hr hD hQ hC hW A d c J b b₀ l hε hK
  refine ⟨T₀,Ymin,?_⟩
  intro T hT Y₀ hY N pool H M _ valid harmonic growth few pos
    B I X L _ _ _ _ _ _ outside q v Hist _ P s n target discard supp leftS rightS bad ρ
    E adapt nest covers test
  have hb : Support.mass (paired ρ v) bad < ε :=
    (h T hT Y₀ hY valid harmonic growth few pos outside q v E).2
  have hρ (t : B) : 0 ≤ ρ t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have rate := Trials.rate_le_one hD
  refine lt_of_le_of_lt (mix v ρ hρ (outside_total E pos) (bad := bad)
    (discard := discard) (mul_nonneg (Nat.cast_nonneg s)
      (pow_nonneg (sub_nonneg.mpr rate) n)) ?_)
      (add_lt_add_right (add_lt_add_right hb _) _)
  intro t
  refine failure (P t) (fun z => bad ⟨t,z⟩) (law (v t)) (adapt t) (nest t) ?_ rate (covers t)
  intro i hi j hj x hx pending active
  exact tested_lower _ (test t i hi j hj x hx pending active) hx

end Selmer.PrimeWindow

#print axioms Selmer.PrimeWindow.outside_total
#print axioms Selmer.PrimeWindow.mix
#print axioms Selmer.PrimeWindow.adaptive
