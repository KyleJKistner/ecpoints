import Bridge.HaarFinitePrepared

/-!
# First-hit indices on a common set of fair switch bits

The largest array at precision m has (m-1)l positions. Reserve r trials
per position. Each target uses its own first successes in the initial
blocks of this same space. Choices for distinct targets can overlap.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement Selmer
open scoped Classical

variable {j l m r : ℕ} {Ω J : Type*}

/-- The trial space is fixed before the history is sampled. -/
abbrev TrialSlots (m l r : ℕ) := Fin ((m - 1) * l * r)

/-- Use the initial j*l blocks for a target of order j. -/
def trialPositions (hj : j < m) (l r : ℕ) : Fin (j * l) × Fin r ↪ TrialSlots m l r :=
  finProdFinEquiv.toEmbedding.trans
    (Fin.castLEEmb (Nat.mul_le_mul_right r (Nat.mul_le_mul_right l (show j ≤ m - 1 by omega))))

/-- Select the first clean success of each block. -/
def firstTrials {s : ℕ} (P : Trials.Search Ω J) {x : Ω} (hx : P.found s r x) :
    Fin s → Fin r :=
  (P.indices hx).choose

theorem firstTrials_chosen {s : ℕ} (P : Trials.Search Ω J) {x : Ω}
    (hx : P.found s r x) (q : Fin s) :
    P.chosen q.val (firstTrials P hx q).val x :=
  (P.indices hx).choose_spec q

theorem firstTrials_unique {s : ℕ} (P : Trials.Search Ω J) {x : Ω}
    (hx : P.found s r x) (q : Fin s) (a : Fin r) (ha : P.chosen q.val a.val x) :
    firstTrials P hx q = a :=
  Fin.ext (P.chosen_unique (firstTrials_chosen P hx q) ha)

/-- The selected array embeds into the common space without a disjointness
hypothesis across the different searches. -/
def chosenSlots (hj : j < m) (P : Trials.Search Ω J) {x : Ω}
    (hx : P.found (j * l) r x) : Fin j × Fin l ↪ TrialSlots m l r where
  toFun y := trialPositions hj l r (finProdFinEquiv y, firstTrials P hx (finProdFinEquiv y))
  inj' := by
    intro y z he
    exact finProdFinEquiv.injective (congrArg Prod.fst ((trialPositions hj l r).injective he))

theorem chosenSlots_val (hj : j < m) (P : Trials.Search Ω J) {x : Ω}
    (hx : P.found (j * l) r x) (i : Fin j) (h : Fin l) :
    (chosenSlots hj P hx (i, h)).val =
      (firstTrials P hx (finProdFinEquiv (i, h))).val + r * (h.val + l * i.val) := rfl

variable {p : Nat.Primes} {k d : ℕ} {A : Type} [Fintype A]

/-- Use the existing arithmetic coefficient identity on the first successful
trials. All domain reindexing for the finite character estimate is automatic. -/
theorem realizesShape_of_firstTrials (hj : j < m)
    (P : Trials.Search Ω J) {x : Ω} (hx : P.found (j * l) r x)
    (code : (TrialSlots m l r → Bool) → SkewHermMod p k d m)
    (C : A → Matrix (Fin d) (Fin d) (Coeff p k m)) (n : A → TrialSlots m l r → ℕ)
    (he : ∀ b, quotientEmbedding p k d m (code b) = switchEvaluation (finitePi p k m) C n b)
    (V : ResidualMatrix p d)
    (hc : ∀ f : Fin (j * l) → Fin r, (∀ q, P.chosen q.val (f q).val x) →
      ResidualPattern (fun a => (C a).map (finiteResidue p k (Nat.zero_lt_of_lt hj)))
        (fun a i h => n a (trialPositions hj l r
          (finProdFinEquiv (i, h), f (finProdFinEquiv (i, h))))) V) :
    RealizesShape hj l code V :=
  realizesShape_of_embedding hj code C n he (chosenSlots hj P hx) V
    (hc (firstTrials P hx) (firstTrials_chosen P hx))


section Marked

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {G : Type} [CommGroup G] [Fintype G]
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (d m l r : ℕ) {X : ℝ} {H : Type} [Fintype H]
    (D : PreBits (MarkedSpace G X) H (TrialSlots m l r → Bool))
    (active good : H → Prop)

/-- After fixing the history, a single model with the mixed coefficients
at the first successes produces the entire pointwise input. The observation
space and the model may vary with the history. -/
theorem prepared_of_block_models
    (hd : ∀ h, good h → ∀ b, dimension ℓ twist (D.draw h b) = d ↔ active h)
    (hmodel : ∀ h, good h → active h →
      ∃ (seen : LocalProfile E p k)
        (code : (TrialSlots m l r → Bool) → SkewHermMod p k d m)
        (A : Type) (_ : Fintype A) (C : A → Matrix (Fin d) (Fin d) (Coeff p k m))
        (n : A → TrialSlots m l r → ℕ),
        (∀ b, profileOf E p k (ℓ.comp (D.draw h b).1) = seen) ∧
        (∀ b, Presents ℓ twist (quotientCodes p k d m) (D.draw h b) (code b)) ∧
        (∀ b, quotientEmbedding p k d m (code b) = switchEvaluation (finitePi p k m) C n b) ∧
        ∀ t : Target d m, ∃ (U V : Type) (P : Trials.Search U V) (x : U),
          P.found (t.order * l) r x ∧
          ∀ f : Fin (t.order * l) → Fin r, (∀ q, P.chosen q.val (f q).val x) →
            ResidualPattern (fun a => (C a).map (finiteResidue p k (Nat.zero_lt_of_lt t.below)))
              (fun a i c => n a (trialPositions t.below l r
                (finProdFinEquiv (i, c), f (finProdFinEquiv (i, c))))) (t.matrix p)) :
    Prepared ℓ twist d m l D active good := by
  refine ⟨hd, ?_⟩
  intro h hg ha
  obtain ⟨seen, code, A, _, C, n, hp, hv, he, hs⟩ := hmodel h hg ha
  refine ⟨seen, code, hp, hv, ?_⟩
  intro t
  obtain ⟨U, V, P, x, hx, hc⟩ := hs t
  exact realizesShape_of_firstTrials t.below P hx code C n he (t.matrix p) hc

end Marked
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.firstTrials_chosen
#print axioms ECPoints.Conductor.HaarFinite.firstTrials_unique
#print axioms ECPoints.Conductor.HaarFinite.chosenSlots_val
#print axioms ECPoints.Conductor.HaarFinite.realizesShape_of_firstTrials
#print axioms ECPoints.Conductor.HaarFinite.prepared_of_block_models
