import Bridge.HaarFiniteFrequencyTransfer

/-!
# Finite unions of exceptional events in a varying finite sample

The sample may be empty at some cutoffs. No conditioning on earlier
successes is needed for these bounds.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Filter Topology Asymptotics
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  {S : PrimeSet} {I : ℝ → PrimeSet} {A : ℝ → Nat.Primes → Finset G}

variable {Ω : ℝ → Type*} {P Q : ∀ X, Ω X → Prop}

def rare (P : ∀ X, Ω X → Prop) : Prop :=
  Tendsto (fun X => prob (P X)) atTop (𝓝 0)

theorem rare.never : rare (Ω := Ω) (fun _ _ => False) := by
  simp [rare,prob]

variable [∀ X, Finite (Ω X)]

theorem prob_le_of_imp {B : Type*} [Finite B] {U V : B → Prop}
    (hu : ∀ x, U x → V x) : prob U ≤ prob V := by
  have le : Nat.card (Subtype U) ≤ Nat.card (Subtype V) :=
    Nat.card_le_card_of_injective (fun x => (⟨x.val,hu x.val x.property⟩ : Subtype V))
      (fun _ _ h => Subtype.ext (congrArg (fun t : Subtype V => t.val) h))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr le) (Nat.cast_nonneg _)

theorem rare.weaken (hP : rare P)
    (h : ∀ᶠ X in atTop, ∀ x, Q X x → P X x) : rare Q :=
  squeeze_zero' (Eventually.of_forall fun _ => prob_nonneg _)
    (h.mono (fun _ hx => prob_le_of_imp hx)) hP

theorem rare.subset (hP : rare P) (h : ∀ X x, Q X x → P X x) : rare Q :=
  hP.weaken (Eventually.of_forall h)

theorem rare.union (hP : rare P) (hQ : rare Q) :
    rare (fun X x => P X x ∨ Q X x) := by
  unfold rare at *
  have h := hP.add hQ
  rw [zero_add] at h
  refine squeeze_zero (fun _ => prob_nonneg _) (fun X => ?_) h
  let := Fintype.ofFinite (Ω X)
  exact prob_cover (fun _ hx => hx)

theorem rare.finite {ι : Type*} (s : Finset ι) (U : ι → ∀ X, Ω X → Prop)
    (h : ∀ i ∈ s, rare (U i)) :
    rare (fun X x => ∃ i ∈ s, U i X x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty,false_and,exists_false] using
      (rare.never (Ω := Ω))
  | @insert i s hi ih =>
    have hu := (h i (Finset.mem_insert_self _ _)).union
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    apply hu.subset
    rintro X x ⟨k,hk,u⟩
    rcases Finset.mem_insert.mp hk with rfl | hs
    · exact Or.inl u
    · exact Or.inr ⟨k,hs,u⟩

theorem rare.exists_finite {ι : Type*} [Finite ι] (U : ι → ∀ X, Ω X → Prop)
    (h : ∀ i, rare (U i)) :
    rare (fun X x => ∃ i, U i X x) := by
  let := Fintype.ofFinite ι
  simpa only [Finset.mem_univ,true_and] using rare.finite Finset.univ U (fun i _ => h i)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.rare.union
#print axioms ECPoints.Conductor.HaarFinite.Tame.rare.finite
#print axioms ECPoints.Conductor.HaarFinite.Tame.rare.exists_finite
