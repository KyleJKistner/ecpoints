import Bridge.PowerLocalSplitSupport
import Bridge.PowerLocalConditioning

/-!
# Uniform tame labels at a fixed conductor

A fixed conductor fiber is a product of the allowed label types. A rectangular
event has probability equal to the product of its local proportions, with
zero on an empty fiber. Marginals are used only on inhabited fibers.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
namespace ECPoints.PowerLocal.Labels
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open Conditioning
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {X : ℝ} {m : ℕ}

abbrev Fiber (G : Type) [CommGroup G] [Fintype G] (S : PrimeSet) (m : ℕ) :=
  ∀ q : ↥m.primeFactors, ↥(labels G S (prime q))

def proportion (S : PrimeSet) (q : Nat.Primes) (P : G → Prop) : ℝ :=
  prob (fun g : ↥(labels G S q) => P g.val)

theorem proportion_filter (S : PrimeSet) (q : Nat.Primes) (P : G → Prop) :
    proportion S q P = ((labels G S q).filter P).card / ((labels G S q).card : ℝ) := by
  let e : {g : ↥(labels G S q) // P g.val} ≃ ↥((labels G S q).filter P) :=
    { toFun := fun g => ⟨g.val.val, Finset.mem_filter.mpr ⟨g.val.property, g.property⟩⟩
      invFun := fun g => ⟨⟨g.val, (Finset.mem_filter.mp g.property).1⟩,
        (Finset.mem_filter.mp g.property).2⟩ }
  rw [proportion, prob, Nat.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe]

theorem proportion_subset {q : Nat.Primes} {A : Finset G} (h : A ⊆ labels G S q) :
    proportion S q (fun g => g ∈ A) = (A.card : ℝ) / (labels G S q).card := by
  let e : {g : ↥(labels G S q) // g.val ∈ A} ≃ ↥A :=
    { toFun := fun g => ⟨g.val.val, g.property⟩
      invFun := fun g => ⟨⟨g.val, h g.property⟩, g.property⟩ }
  rw [proportion, prob, Nat.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe]

theorem prob_true {A : Type*} [Finite A] [Nonempty A] :
    prob (fun _ : A => True) = 1 := by
  rw [prob, Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : A => True) (fun _ => trivial))]
  exact div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

theorem prob_false {A : Type*} : prob (fun _ : A => False) = 0 := by
  simp [prob]

/-- The exact product law for all coordinates simultaneously. -/
theorem rectangle (P : ↥m.primeFactors → G → Prop) :
    prob (fun v : Fiber G S m => ∀ i, P i (v i).val) =
      ∏ i, proportion S (prime i) (P i) := by
  let e := Equiv.subtypePiEquivPi
    (β := fun i : ↥m.primeFactors => ↥(labels G S (prime i))) (p := fun i g => P i g.val)
  unfold proportion prob Fiber
  rw [Nat.card_congr e, Nat.card_pi, Nat.card_pi, Nat.cast_prod, Nat.cast_prod,
    Finset.prod_div_distrib]

/-- The actual sample fiber at m, with its labels in the original order. -/
def fiberEquiv (G : Type) [CommGroup G] [Fintype G] (S : PrimeSet) (m : ↥(conductors X)) :
    Fiber G S m.val ≃ {x : Sample G S X // x.1 = m} := by
  refine Equiv.ofBijective (fun v => ⟨⟨m, v⟩, rfl⟩) ⟨?_, ?_⟩
  · intro a b h
    exact eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  · rintro ⟨⟨k, v⟩, h⟩
    change k = m at h
    subst k
    exact ⟨v, rfl⟩

theorem independent (S : PrimeSet) (m : ↥(conductors X))
    (P : ↥m.val.primeFactors → G → Prop) :
    prob (fun x : {x : Sample G S X // x.1 = m} =>
      ∀ i, P i (Split.value x.val (prime i))) =
      ∏ i, proportion S (prime i) (P i) := by
  rw [← prob_equiv (fiberEquiv G S m)]
  change prob (fun v : Fiber G S m =>
    ∀ i, P i (Split.value (⟨m, v⟩ : Sample G S X) (prime i))) = _
  simp only [Split.value_factor]
  exact rectangle P

variable [Nonempty (Fiber G S m)]

private theorem unrestricted (i : ↥m.primeFactors) :
    proportion S (prime i) (fun _ : G => True) = 1 := by
  have : Nonempty ↥(labels G S (prime i)) :=
    ⟨(Classical.arbitrary (Fiber G S m)) i⟩
  exact prob_true

theorem marginal (i : ↥m.primeFactors) (P : G → Prop) :
    prob (fun v : Fiber G S m => P (v i).val) = proportion S (prime i) P := by
  have he : (fun v : Fiber G S m => P (v i).val) =
      fun v => ∀ j, j = i → P (v j).val := by
    funext v
    exact propext ⟨fun h j hj => hj.symm ▸ h, fun h => h i rfl⟩
  rw [he, rectangle (fun j g => j = i → P g)]
  refine (Finset.prod_eq_single_of_mem i (Finset.mem_univ i) ?_).trans ?_
  · intro j _ hji
    simpa only [hji, false_implies] using (unrestricted (G := G) (S := S) j)
  · simp

theorem pair (i j : ↥m.primeFactors) (hij : i ≠ j) (P Q : G → Prop) :
    prob (fun v : Fiber G S m => P (v i).val ∧ Q (v j).val) =
      proportion S (prime i) P * proportion S (prime j) Q := by
  have he : (fun v : Fiber G S m => P (v i).val ∧ Q (v j).val) =
      fun v => ∀ k, (k = i → P (v k).val) ∧ (k = j → Q (v k).val) := by
    funext v
    exact propext ⟨fun h _ => ⟨fun hi => hi.symm ▸ h.1, fun hj => hj.symm ▸ h.2⟩,
      fun h => ⟨(h i).1 rfl, (h j).2 rfl⟩⟩
  rw [he, rectangle (fun k g => (k = i → P g) ∧ (k = j → Q g))]
  have hp (k : ↥m.primeFactors) :
      proportion S (prime k) (fun g => (k = i → P g) ∧ (k = j → Q g)) =
        (if k = i then proportion S (prime k) P else 1) *
        (if k = j then proportion S (prime k) Q else 1) := by
    by_cases hi : k = i
    · subst k
      simp [hij]
    by_cases hj : k = j
    · subst k
      simp [hi]
    simp [hi, hj, unrestricted]
  simp_rw [hp]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']

end ECPoints.PowerLocal.Labels
