import Bridge.Simultaneous
import Bridge.Residual
import Bridge.PrimeSubfield
import Bridge.TorsionFields

/-!
# A uniform finite list of cyclic tests for all intermediate fields

The only varying arithmetic input left in the good part of the tower
is rank control at its top, equivalently a finite Selmer witness.
No field-counting or Haar assertion is assumed or concluded here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000
namespace ECPoints.Curve
open Reduction PrimeSubfield Displacement

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

def AllStable (F : Fields) [NumberField F] : Prop :=
  Stable E ℚ F ∧ ∀ U : IntermediateField ℚ F, Stable E ℚ U

theorem outside (d : ℕ) (hd : 0 < d) :
    ∃ T : Set Fields, T.Finite ∧ (∀ B ∈ T, Cyclic p.val B) ∧
      ∀ (F : Fields) [NumberField F] [IsGalois ℚ F],
        IsPGroup p.val Gal(F/ℚ) → Exponent F d → (∀ B ∈ T, ¬B ≤ F) →
          Old (extension E ℚ F) := by
  obtain ⟨T,ht,hc,h⟩ := tests p.val (exceptional_finite E d hd) (exceptional_ne_bot E d)
  refine ⟨T,ht,hc,?_⟩
  intro F _ _ hG he ha
  exact (old_iff_avoids E d F he).mpr (h F inferInstance inferInstance hG ha)

theorem outside_iff (hi : (residual E p).IsIrreducible)
    (d : ℕ) (hd : 0 < d) :
    ∃ T : Set Fields, T.Finite ∧ (∀ B ∈ T, Cyclic p.val B) ∧
      ∀ (F : Fields) [NumberField F] [IsGalois ℚ F],
        IsPGroup p.val Gal(F/ℚ) → Exponent F d → (∀ B ∈ T, ¬B ≤ F) →
          (AllStable E F ↔ rank E ℚ = rank E F) ∧
          ∀ (q : ℕ) [Fact q.Prime], AllStable E F ↔
            ∃ j, Count.step (variety E) F q j < q^(rank E ℚ+1) := by
  obtain ⟨T,ht,hc,h⟩ := outside E p d hd
  refine ⟨T,ht,hc,?_⟩
  intro F _ _ hG he ha
  have hold := h F hG he ha
  have hp := no_rational_p_torsion E p hi
  refine ⟨⟨fun s => s.1.2.1,fun hr => simultaneous E ℚ F hG hp hr hold⟩,?_⟩
  intro q _
  exact (finite_witness E ℚ F hG hp q).trans (and_iff_right hold)

end ECPoints.Curve

#print axioms ECPoints.Curve.outside
#print axioms ECPoints.Curve.outside_iff
