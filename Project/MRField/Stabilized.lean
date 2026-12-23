import MRField.ArraySequence

/-!
# Selecting one stabilized positive refinement

If the retained density exceeds the endpoint bound, there is an actual
limiting law with a positive refinement on which face supports are
stable. For this single refinement the arithmetic step must fail.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Arrays
open Set Filter MeasureTheory Topology
open MRChecks MRChecks.Relabel MRChecks.Tags
open scoped Classical MeasureTheory
variable {k : ℕ} {ι Γ L Y : Type}

open ArrayLaw Conclusion Blocks Patterns
variable {p colors M cap : ℕ} [hp : Fact p.Prime] {ε : ℝ}

namespace Sequence
variable (T : Sequence k ε) [Fintype Γ] [Fintype L] (m : T.Program Γ L)
    (palette : Γ → Fin k → Fin colors) (x : Vertex (Fin k))

theorem stabilized (sch : Schedule k M colors) (ho : 2 < p) (hc : cap ≤ M)
    (ht : 1/((p:ℝ)-1) < ε * ((M:ℝ) - cap)) :
    let S := description (L := L) palette
    ∃ (g : Filter ℕ) (_hg : g.NeBot) (le : g ≤ atTop)
      (θ : ProbabilityMeasure (Records k Γ L))
      (lim : Tendsto (T.law m) g (𝓝 θ)),
      ε ≤ (θ : Measure (Records k Γ L)).real (S.B x) ∧
      ∃ (i : S.Γ) (r : ArrayData.Refinement (M := M) S
        (fun σ h => (T.symmetric m palette σ h).filter_mono le) lim x p cap i),
        Fixed S.flag r ∧ ¬ Nonempty (Endpoint.Supply (θ : Measure (Records k Γ L)) p sch
          (chain S.C x) (S.B x) (r.event x) cap) := by
  intro S
  obtain ⟨g,hg,le,θ,lim⟩ := T.limit m
  let μ : Measure (Records k Γ L) := θ
  have hz := T.lower m palette lim x
  have hb := (S.closed x).isOpen.measurableSet
  have hi : ∀ w j, j < k → chain S.C x w j ≤ chain S.C x w (j+1) :=
    fun w j _ => ArrayLaw.growing S x w j
  have htop : ∀ w j, j ≤ k → chain S.C x w j ≤ (inferInstance : MeasurableSpace _) :=
    fun w j _ => ArrayLaw.top S x w j
  have hl : 1/((p:ℝ)-1) < μ.real (S.B x) * ((M:ℝ)-cap) :=
    ht.trans_le (mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr (Nat.cast_le.mpr hc)))
  have hlow := positive_low μ (p:ℝ) _ (S.B x) k
    (by exact_mod_cast hp.out.one_lt) hb hi htop M cap hl
  have hs : Symmetric S (T.law m) g := fun σ h => (T.symmetric m palette σ h).filter_mono le
  obtain ⟨i,⟨r⟩⟩ := ArrayLaw.available S hs lim x p M cap hlow
  obtain ⟨s,_,stable⟩ := Patterns.select S.flag r
  refine ⟨g,hg,le,θ,lim,hz,i,s,stable,fun h => hl.not_ge ?_⟩
  apply Endpoint.estimate μ p sch _ _ cap ho hb hi htop
  intro _
  refine ⟨s.event x,s.pos,?_,h⟩
  filter_upwards [s.sub x] with ω hw
  exact fun he => (hw he).1

end Sequence
end MRField.Arrays
#print axioms MRField.Arrays.Sequence.stabilized
