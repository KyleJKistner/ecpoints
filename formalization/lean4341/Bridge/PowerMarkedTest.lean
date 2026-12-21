import Bridge.PowerMarkedLoss

/-!
# Tightness from silent-site tests on the actual marked sample

The multiplicity cap stays fixed. The number of hidden label values
may depend on the tolerance. Both apply before restricting to the good
event. No convergence rate for the exceptional set is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℝ → ℕ)

open ECPoints.PowerLocal.Conditioning

variable (S : Finset Nat.Primes) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)

section
variable {E p k odd ℓ X}

structure SilentCover.Tests (A : SilentCover E p k odd ℓ X)
    (L M : ℕ) (Good : ↥(MarkedSpace G X) → Prop) (ε : ℝ) : Prop where
  cap : MultiplicityLE A.cell M
  split : ∀ i, ((A.J i).model (A.y i) odd).tests F (T X) S
  size : ∀ i, ((A.J i).model (A.y i) odd).fits
  found : ∀ φ, Good φ → ∃ i, A.cell i φ
  small : A.Small L Good ε

end

def SilentTests (M : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ᶠ X : ℝ in atTop, ∃ A : SilentCover E p k odd ℓ X,
    ∃ Good : ↥(MarkedSpace G X) → Prop,
      prob (fun φ => ¬Good φ) < ε ∧ A.Tests F T S L M Good ε

theorem bands_of_silent {M : ℕ} (h : SilentTests E p k odd ℓ F T S M) :
    BandCounts E p k odd hG ℓ F T S := by
  intro ε he
  let δ := ε / (1 + 2 * (M : ℝ))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ * (1 + 2 * M) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨L,hl⟩ := h δ hd
  refine ⟨(L : ℚ) * M,?_⟩
  filter_upwards [hl] with X hx
  obtain ⟨A,Good,hbad,u⟩ := hx
  let := (markedSpace_finite (Patching.marked_kw p odd hG) X).fintype
  refine ⟨A.bands L,⟨u.split,u.size,A.bound L u.cap⟩,?_⟩
  refine (A.loss hG L u.cap hd.le u.found u.small).trans_lt ?_
  have hh := mul_le_mul_of_nonneg_left hbad.le (Nat.cast_nonneg (α := ℝ) M)
  linarith only [hbad,hh,hd']

variable [Nontrivial G]

include hi hG covers in
theorem tight_of_silent {M : ℕ} (ht : Tendsto T atTop atTop)
    (h : SilentTests E p k odd ℓ F T S M) : TightAt ℓ (family E p k odd ℓ) :=
  tight_of_bands E p k odd hi hG ℓ F T S covers ht
    (bands_of_silent E p k odd hG ℓ F T S h)

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.bands_of_silent
#print axioms ECPoints.Conductor.Primitive.tight_of_silent
