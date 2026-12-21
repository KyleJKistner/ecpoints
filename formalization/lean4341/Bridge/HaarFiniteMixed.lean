import Bridge.HaarFiniteArrayTransfer
import Bridge.HaarFiniteLayers

/-!
# Mixed arrays in the actual coefficient quotient

A faithful additive coding of the reduction of SkewHerm starts in layer one
and ends in the zero layer at precision m. Thus a retained experiment whose
available mixed terms span the successive layers supplies every array in
the joint Haar reduction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open Filter
open ECPoints.Statement
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {G : Type} [CommGroup G] [Fintype G] {k d m : ℕ}

/-- The uniformizer in the coefficient quotient used for the reduced matrices. -/
def finitePi (p : Nat.Primes) (k m : ℕ) : CycloRing p k ⧸ Ideal.span {piPow p k m} :=
  Ideal.Quotient.mk _ (piPow p k 1)

theorem finitePi_pow_zero (p : Nat.Primes) (k m : ℕ) : finitePi p k m ^ m = 0 := by
  unfold finitePi
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_dvd]
  simp [piPow]

namespace Codes

variable (C : Codes p k d m) [AddCommGroup C.T]

/-- The finite codes identify additively with the actual reduction image. -/
structure IsImage : Prop where
  add : ∀ x y, C.matrix (x + y) = C.matrix x + C.matrix y
  inj : Function.Injective C.matrix
  onto : Function.Surjective C.encode

variable {C}

/-- Entrywise realization of the finite group. -/
def IsImage.embedding (h : C.IsImage) :
    C.T →+ Matrix (Fin d) (Fin d) (CycloRing p k ⧸ Ideal.span {piPow p k m}) :=
  AddMonoidHom.mk' C.matrix h.add

theorem IsImage.first (h : C.IsImage) (x : C.T) :
    InLayer (finitePi p k m) h.embedding 1 x := by
  obtain ⟨U, rfl⟩ := h.onto x
  intro r s
  change finitePi p k m ^ 1 ∣ C.matrix (C.encode U) r s
  rw [pow_one, C.correct]
  have hu : piPow p k 1 ∣ U.1 r s := by
    simpa only [piPow, pow_one] using U.2.1 r s
  exact map_dvd (Ideal.Quotient.mk (Ideal.span {piPow p k m})) hu

theorem IsImage.last (h : C.IsImage) :
    layer (finitePi p k m) h.embedding m = ⊥ :=
  layer_terminal h.inj (finitePi_pow_zero p k m)

theorem IsImage.hasArray (h : C.IsImage) {B : Type*} {l : ℕ} {code : B → C.T}
    (hs : SpansLayers (finitePi p k m) h.embedding m l code)
    (ψ : AddChar C.T ℂ) (hψ : ψ ≠ 0) :
    HasArray m l ψ code :=
  hs.hasArray h.first h.last ψ hψ

end Codes

section Marked

variable (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    {C : Codes p k d m} [AddCommGroup C.T] (hC : C.IsImage)

/-- At one conductor cutoff the arithmetic conditions refer only to the
retained subdistribution, fixed profiles, matrix presentations and
the archived mixed-coefficient equations on generators. -/
def MarkedMixedArrays (l : ℕ) (X η : ℝ) : Prop :=
  ∃ (H B : Type) (_ : Fintype H) (_ : Fintype B)
    (D : Switches (MarkedSpace G X) C.T H B)
    (active : H → Prop) (seen : H → LocalProfile E p k),
    (∀ h b, dimension ℓ twist (D.draw h b) = d ↔ active h) ∧
    (∀ h b, active h → profileOf E p k (ℓ.comp (D.draw h b).1) = seen h) ∧
    (∀ h b, active h → Presents ℓ twist C (D.draw h b) (D.code h b)) ∧
    D.discarded (fun φ => dimension ℓ twist φ = d) < η ∧
    ∀ h, active h → SpansLayers (finitePi p k m) hC.embedding m l (D.code h)

theorem MarkedMixedArrays.markedArrays {l : ℕ} {X η : ℝ}
    (h : MarkedMixedArrays ℓ twist hC l X η) : MarkedArrays ℓ twist C l X η := by
  obtain ⟨H, B, hH, hB, D, active, seen, hd, hp, hv, hloss, hs⟩ := h
  exact ⟨H, B, hH, hB, D, active, seen, hd, hp, hv, hloss,
    fun ψ hψ a ha => hC.hasArray (hs a ha) ψ hψ⟩

/-- Discharge the array premise of theoremJointHaar_of_cofinal_arrays
without any hypothesis about characters or test probabilities. -/
theorem arrayInput_of_mixed
    (h : ∃ᶠ l : ℕ in atTop, ∀ η : ℝ, 0 < η →
      ∀ᶠ X : ℝ in atTop, MarkedMixedArrays ℓ twist hC l X η) :
    ArrayInput ℓ twist C := by
  refine h.mono fun l hl η hη => ?_
  filter_upwards [hl η hη] with X hX
  exact hX.markedArrays ℓ twist hC

end Marked

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.Codes.IsImage.first
#print axioms ECPoints.Conductor.HaarFinite.Codes.IsImage.last
#print axioms ECPoints.Conductor.HaarFinite.Codes.IsImage.hasArray
#print axioms ECPoints.Conductor.HaarFinite.arrayInput_of_mixed
