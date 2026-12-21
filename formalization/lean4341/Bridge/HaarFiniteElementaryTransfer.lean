import Bridge.HaarFiniteGenerators

/-!
# Transfer from marked switches with explicit residue coefficients

The active histories have fixed profile and dimension. The remaining
coefficient checks in each positive degree involve only elementary
residue matrices, with no quantification over characters.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open Filter
open ECPoints.Statement
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {G : Type} [CommGroup G] [Fintype G] {k : ℕ}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (d m : ℕ)

/-- The switches represent retained marked histories at one cutoff. -/
def MarkedElementaryArrays (l : ℕ) (X η : ℝ) : Prop :=
  ∃ (H B : Type) (_ : Fintype H) (_ : Fintype B)
    (D : Switches (MarkedSpace G X) (SkewHermMod p k d m) H B)
    (active : H → Prop) (seen : H → LocalProfile E p k),
    (∀ h b, dimension ℓ twist (D.draw h b) = d ↔ active h) ∧
    (∀ h b, active h → profileOf E p k (ℓ.comp (D.draw h b).1) = seen h) ∧
    (∀ h b, active h → Presents ℓ twist (quotientCodes p k d m) (D.draw h b) (D.code h b)) ∧
    D.discarded (fun φ => dimension ℓ twist φ = d) < η ∧
    ∀ h, active h → ElementaryArrays l (D.code h)

theorem MarkedElementaryArrays.markedArrays (hp : 3 ≤ p.val) {l : ℕ} {X η : ℝ}
    (h : MarkedElementaryArrays ℓ twist d m l X η) :
    letI := quotientGroup p k d m
    MarkedArrays ℓ twist (quotientCodes p k d m) l X η := by
  let := quotientGroup p k d m
  obtain ⟨H, B, hH, hB, D, active, seen, hd, hprof, hv, hloss, hs⟩ := h
  exact ⟨H, B, hH, hB, D, active, seen, hd, hprof, hv, hloss,
    fun ψ hψ a ha => (hs a ha).hasArray hp ψ hψ⟩

/-- Arbitrarily many columns at fixed dimension and precision.
The discarded mass can be made arbitrarily small after fixing the columns. -/
def ElementaryInput : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop,
    MarkedElementaryArrays ℓ twist d m l X η

theorem quotient_arrayInput_of_elementary (hp : 3 ≤ p.val)
    (h : ElementaryInput ℓ twist d m) :
    letI := quotientGroup p k d m
    ArrayInput ℓ twist (quotientCodes p k d m) := by
  let := quotientGroup p k d m
  refine h.mono fun l hl η hη => ?_
  filter_upwards [hl η hη] with X hX
  exact hX.markedArrays ℓ twist d m hp

theorem quotient_fourier_of_elementary (hp : 3 ≤ p.val)
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (h : ElementaryInput ℓ twist d m) :
    letI := quotientGroup p k d m
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
      MarkedFourierEstimate ℓ twist (quotientCodes p k d m) X ε := by
  let := quotientGroup p k d m
  exact markedFourierEstimate_of_arrays ℓ twist (quotientCodes p k d m) hKW
    (quotient_arrayInput_of_elementary ℓ twist d m hp h)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.MarkedElementaryArrays.markedArrays
#print axioms ECPoints.Conductor.HaarFinite.quotient_arrayInput_of_elementary
#print axioms ECPoints.Conductor.HaarFinite.quotient_fourier_of_elementary
