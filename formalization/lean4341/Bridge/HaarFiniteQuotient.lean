import Bridge.HaarFiniteAssembly
import Bridge.HaarFiniteMixed

/-!
# Mixed generators and cancellation on the skew-Hermitian quotient

The matrix map of quotientCodes is additive and faithful. Uniformity of the
Haar reduction is already proved for this group. The finite character estimate
below now uses only the algebraic mixed generators in each successive layer.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open Filter
open ECPoints.Statement
open scoped Classical

section Quotient

variable (p : Nat.Primes) (k d m : ℕ)

/-- The bijection onto the image also respects the quotient group law. -/
theorem quotient_isImage :
    letI := quotientGroup p k d m
    (quotientCodes p k d m).IsImage := by
  let := quotientGroup p k d m
  refine ⟨?_, ?_, skewHermQuot_surjective p k d m⟩
  · intro x y
    obtain ⟨U, rfl⟩ := skewHermQuot_surjective p k d m x
    obtain ⟨V, rfl⟩ := skewHermQuot_surjective p k d m y
    let q := skewHermQuot p k d m
    let e := skewHermModEquivRange p k d m
    change (e (q U + q V)).1 = (e (q U)).1 + (e (q V)).1
    rw [← map_add]
    ext i j
    exact map_add (Ideal.Quotient.mk (Ideal.span {piPow p k m})) (U.1 i j) (V.1 i j)
  · exact fun _ _ h => (skewHermModEquivRange p k d m).injective (Subtype.ext h)

/-- The actual finite group embedded as matrices over the coefficient quotient. -/
def quotientEmbedding :
    SkewHermMod p k d m →+
      Matrix (Fin d) (Fin d) (CycloRing p k ⧸ Ideal.span {piPow p k m}) :=
  letI := quotientGroup p k d m
  (quotient_isImage p k d m).embedding

@[simp] theorem quotientEmbedding_apply (U : SkewHerm p k d) :
    quotientEmbedding p k d m (skewHermQuot p k d m U) = reduce m U := rfl

theorem quotient_first (x : SkewHermMod p k d m) :
    InLayer (finitePi p k m) (quotientEmbedding p k d m) 1 x := by
  let := quotientGroup p k d m
  exact (quotient_isImage p k d m).first x

theorem quotient_terminal :
    layer (finitePi p k m) (quotientEmbedding p k d m) m = ⊥ := by
  let := quotientGroup p k d m
  exact (quotient_isImage p k d m).last

/-- Every nontrivial character of the actual quotient has a final visible
order strictly between zero and m. -/
theorem quotient_last_visible (ψ : AddChar (SkewHermMod p k d m) ℂ) (hψ : ψ ≠ 0) :
    ∃ j, 1 ≤ j ∧ j < m ∧
      ¬layer (finitePi p k m) (quotientEmbedding p k d m) j ≤ killed ψ ∧
      layer (finitePi p k m) (quotientEmbedding p k d m) (j + 1) ≤ killed ψ :=
  last_visible (quotient_first p k d m) (quotient_terminal p k d m) ψ hψ

/-- For a fixed quotient, a single cutoff works for all switch spaces, all
codes realizing mixed generators, and all nontrivial characters. -/
theorem quotient_cancellation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ (B : Type) [Fintype B] (code : B → SkewHermMod p k d m),
      SpansLayers (finitePi p k m) (quotientEmbedding p k d m) m l code →
      ∀ ψ : AddChar (SkewHermMod p k d m) ℂ, ψ ≠ 0 →
        ‖∑ b, ψ (code b)‖ ≤ (Fintype.card B : ℝ) * ε := by
  let : Fintype (SkewHermMod p k d m) := (quotientCodes p k d m).finite
  filter_upwards [arrays_eventually_small (SkewHermMod p k d m) m hε] with l hl
  intro B _ code hs ψ hψ
  exact (hs.hasArray (quotient_first p k d m) (quotient_terminal p k d m) ψ hψ).sum_le hl

end Quotient

section Marked

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {G : Type} [CommGroup G] [Fintype G] {k : ℕ}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (d m : ℕ)

/-- The arithmetic criterion for the actual quotient, with no Haar or
character hypothesis. -/
def QuotientMixedInput : Prop :=
  letI := quotientGroup p k d m
  ∃ᶠ l : ℕ in atTop, ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop,
    MarkedMixedArrays ℓ twist (quotient_isImage p k d m) l X η

theorem quotient_arrayInput_of_mixed (h : QuotientMixedInput ℓ twist d m) :
    letI := quotientGroup p k d m
    ArrayInput ℓ twist (quotientCodes p k d m) := by
  let := quotientGroup p k d m
  exact arrayInput_of_mixed ℓ twist (quotient_isImage p k d m) h

theorem quotient_fourier_of_mixed
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (h : QuotientMixedInput ℓ twist d m) :
    letI := quotientGroup p k d m
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      MarkedFourierEstimate ℓ twist (quotientCodes p k d m) X ε := by
  let := quotientGroup p k d m
  exact markedFourierEstimate_of_arrays ℓ twist (quotientCodes p k d m) hKW
    (quotient_arrayInput_of_mixed ℓ twist d m h)

end Marked

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.quotient_isImage
#print axioms ECPoints.Conductor.HaarFinite.quotient_last_visible
#print axioms ECPoints.Conductor.HaarFinite.quotient_cancellation
#print axioms ECPoints.Conductor.HaarFinite.quotient_arrayInput_of_mixed
#print axioms ECPoints.Conductor.HaarFinite.quotient_fourier_of_mixed
