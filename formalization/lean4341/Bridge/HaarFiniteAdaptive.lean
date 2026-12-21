import Bridge.HaarFiniteBoxTrials

/-!
# Removing repeated charges from adaptive estimates

The event in Selmer.PrimeWindow.adaptive contains all discarded histories.
Subtract its common discard term separately at each target before applying
the finite union bound.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

namespace ECPoints.Conductor.HaarFinite.Subboxes

open ECPoints.Statement Selmer Selmer.Boxes Selmer.Conductors
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {G : Type} [CommGroup G] [Fintype G] {k : ℕ}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (d m l : ℕ) (s M : Target d m → ℕ) (n : ℕ) {X τ : ℝ}
    {D B : Type} {I : D → Type} {Y L : (a : D) → I a → Type}
    [Fintype D] [Fintype B] [Nonempty B]
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    [∀ a i, Fintype (Y a i)] [∀ a i, DecidableEq (L a i)] [∀ a i, Fintype (L a i)]
    (R : D → Prop) (v : ∀ a i, Y a i → L a i)
    (mask : B → ∀ a : {a // R a}, (∀ i, L a.1 i) → I a.1 → Bool)
    (mark : Draw (fun a : {a // R a} => Y a.1) → MarkedExt G)
    (hmem : ∀ x, mark x ∈ MarkedSpace G X) (hinj : Function.Injective mark)
    (Z : ℕ) (hpos : 0 < Nat.card (MarkedSpace G X)) (hZ : Nat.card (MarkedSpace G X) ≤ Z)


/-- Exact subtraction uses only the event identity. No independence,
nonemptiness of the retained event or division by its mass is needed. -/
theorem subtract_discard {H : Type*} [Fintype H] (w : H → ℚ)
    (bad discard active found : H → Prop) :
    Support.mass w (fun z => ¬discard z ∧ (bad z ∨ active z ∧ ¬found z)) +
      Support.mass w discard =
    Support.mass w (fun z => bad z ∨ discard z ∨ (active z ∧ ¬found z)) := by
  unfold Support.mass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hd : discard z <;> simp [hd]

/-- A single rational tolerance works for the coverage gap, the common
discard event and every target-specific estimate. It can be fixed before
choosing any box, history or conductor cutoff. -/
theorem exists_adaptive_budget (K : Type*) [Fintype K] {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ (gap : ℝ) (loss : ℚ), gap ≤ (ε : ℝ) → loss ≤ ε →
      gap + ((loss + ∑ _t : K, ε : ℚ) : ℝ) < τ := by
  have hp : 0 < (Fintype.card K : ℝ) + 2 := by positivity
  obtain ⟨ε, hε, hlt⟩ := exists_rat_btwn (div_pos hτ hp)
  refine ⟨ε, Rat.cast_pos.mp hε, ?_⟩
  intro gap loss hgap hloss
  calc
    _ ≤ (ε : ℝ) + ((ε + ∑ _t : K, ε : ℚ) : ℝ) :=
      add_le_add hgap (Rat.cast_le.mpr (add_le_add hloss le_rfl))
    _ = (ε : ℝ) * ((Fintype.card K : ℝ) + 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Rat.cast_add,
        Rat.cast_mul, Rat.cast_natCast]
      ring
    _ < τ := (lt_div_iff₀ hp).mp hlt

/-- Use a bound in the form returned by Selmer.PrimeWindow.adaptive.
A successful active history must avoid the bad event for every target. -/
theorem trialAt_of_adaptive
    (target discard : Pair v → Prop) (bad found : Target d m → Pair v → Prop)
    (ε : Target d m → ℚ)
    (hprep : Prepared ℓ twist d m l
      (PreBits.ofCountedBoxes (labels R v) mask mark hmem hinj Z hpos hZ)
      (fun z => target (includePair R v z))
      (survives (fun z => target (includePair R v z))
        (fun z => discard (includePair R v z))
        (fun t z => ¬bad t (includePair R v z) ∧ found t (includePair R v z))))
    (hcost : ∀ t, Support.mass (paired (outsideMass Z Y) v)
        (fun z => bad t z ∨ discard z ∨ (target z ∧ ¬found t z)) <
      ε t + Support.mass (paired (outsideMass Z Y) v) discard +
        (s t : ℚ) * (1 - 1 / (2 * (M t : ℚ))) ^ n)
    (hloss : (1 - (Fintype.card (Draw (fun a : {a // R a} => Y a.1)) : ℝ) / Z) +
      ((Support.mass (paired (outsideMass Z Y) v) discard + ∑ t, ε t : ℚ) : ℝ) < τ) :
    TrialAt ℓ twist d m l s M n X τ := by
  refine trialAt_of_counted ℓ twist d m l s M n R v mask mark hmem hinj Z hpos hZ
    (fun z => target (includePair R v z)) discard
    (fun t z => ¬bad t (includePair R v z) ∧ found t (includePair R v z))
    (fun t z => ¬discard z ∧ (bad t z ∨ target z ∧ ¬found t z)) ε hprep ?_ ?_ hloss
  · intro t z hd ha hn
    refine ⟨hd, ?_⟩
    by_cases hb : bad t (includePair R v z)
    · exact Or.inl hb
    · exact Or.inr ⟨ha, fun hf => hn ⟨hb, hf⟩⟩
  · intro t
    have hc := hcost t
    rw [← subtract_discard, add_right_comm (ε t)] at hc
    exact (lt_of_add_lt_add_right hc).le

end ECPoints.Conductor.HaarFinite.Subboxes

#print axioms ECPoints.Conductor.HaarFinite.Subboxes.subtract_discard
#print axioms ECPoints.Conductor.HaarFinite.Subboxes.exists_adaptive_budget
#print axioms ECPoints.Conductor.HaarFinite.Subboxes.trialAt_of_adaptive
