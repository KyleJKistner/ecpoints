import MRChecks.ReadStep
import MRChecks.Refinement

/-!
# Stabilizing the finite face records

The same finite alphabet records all candidate lattices, scales and
reductions. Fixing its positive support on each face at once makes all
subsequent selections using these supports stationary. The admissible
events and auxiliary tag sets have no fixed complexity bound.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Patterns
open Set Filter MeasureTheory MRChecks.Relabel MRChecks.Tags MRChecks.Predicate
open scoped MeasureTheory

variable {ι Ω L : Type} [DecidableEq ι] [amb : MeasurableSpace Ω]
    {μ : Measure Ω} {C : Tests ι Ω} {A : Action C μ}
    {x : Vertex ι} {B : Family ι Ω}

structure Cut (A : Action C μ) (x : Vertex ι) (B : Family ι Ω) where
  aux : Finset (Tag ι)
  off : ∀ i, (i,x i) ∉ aux
  event : Family ι Ω
  reg : Regular A aux event
  pos : 0 < μ (event x)
  sub : ∀ y, event y ≤ᵐ[μ] B y

instance : Preorder (Cut A x B) where
  le r s := s.aux ⊆ r.aux ∧ ∀ y, r.event y ≤ᵐ[μ] s.event y
  le_refl _ := ⟨Finset.Subset.refl _,fun _ => EventuallyLE.rfl⟩
  le_trans _ _ _ h g := ⟨g.1.trans h.1,fun y => (h.2 y).trans (g.2 y)⟩

def first (h : Regular A ∅ B) (pos : 0 < μ (B x)) : Cut A x B :=
  ⟨∅,by simp,B,h,pos,fun _ => EventuallyLE.rfl⟩

def Record (ι Ω L : Type) := Finset ι → Vertex ι → Vertex ι → Ω → L

def Clean (U : Finset (Tag ι)) (H : Finset ι) (y a : Vertex ι) :=
  (∀ i, (i,y i) ∉ U) ∧ (∀ i ∈ H, (i,a i) ∉ U ∧ y i ≠ a i)

def seen (O : Record ι Ω L) (r : Cut A x B) (H : Finset ι) : Set L :=
  {l | ∃ y a, Clean r.aux H y a ∧ 0 < μ (Patch.all r.event y a H ∩ {v | O H y a v = l})}

theorem shrink {r s : Cut A x B} (h : r ≤ s) (H : Finset ι) (y a : Vertex ι) :
    Patch.all r.event y a H ≤ᵐ[μ] Patch.all s.event y a H := by
  have hh : ∀ᵐ z ∂μ, ∀ I : H.powerset, z ∈ r.event (Patch.corner y a I) →
      z ∈ s.event (Patch.corner y a I) := ae_all_iff.mpr (fun _ => h.2 _)
  filter_upwards [hh] with z hz
  exact fun h I hI => hz ⟨I,hI⟩ (h I hI)

variable (O : Record ι Ω L)

theorem monotone : Monotone (seen (A := A) (x := x) (B := B) O) := by
  intro r s h H l hl
  obtain ⟨y,a,⟨off,good⟩,pos⟩ := hl
  refine ⟨y,a,⟨fun i hi => off i (h.1 hi),
    fun i hi => ⟨fun ht => (good i hi).1 (h.1 ht),(good i hi).2⟩⟩,?_⟩
  apply pos.trans_le
  apply measure_mono_ae
  filter_upwards [shrink h H y a] with z hz
  exact fun hy => ⟨hz hy.1,hy.2⟩

def Fixed (r : Cut A x B) := ∀ t ≤ r, seen O t = seen O r

theorem select [Fintype ι] [Finite L] (s : Cut A x B) : ∃ r ≤ s, Fixed O r :=
  Refinement.finite_sets (seen O) (monotone O) s

theorem recorded [Finite L] (r : Cut A x B) {H : Finset ι} {y a : Vertex ι}
    (ok : Clean r.aux H y a) :
    ∀ᵐ v ∂μ, v ∈ Patch.all r.event y a H → O H y a v ∈ seen O r H := by
  have h : ∀ᵐ v ∂μ, ∀ l : L, v ∈ Patch.all r.event y a H →
      O H y a v = l → l ∈ seen O r H := by
    apply ae_all_iff.mpr
    intro l
    by_cases hl : l ∈ seen O r H
    · exact Eventually.of_forall (fun _ _ _ => hl)
    have zero : μ (Patch.all r.event y a H ∩ {v | O H y a v = l}) = 0 := by
      by_contra hz
      exact hl ⟨y,a,ok,pos_iff_ne_zero.mpr hz⟩
    have gone : ∀ᵐ v ∂μ, v ∉ Patch.all r.event y a H ∩ {v | O H y a v = l} := by
      rw [ae_iff]
      simp only [not_not]
      exact zero
    filter_upwards [gone] with z hz
    exact fun h₁ h₂ => False.elim (hz ⟨h₁,h₂⟩)
  exact h.mono (fun _ hv hz => hv _ hz rfl)

variable (r : Cut A x B) {U : Finset (Tag ι)} {F : Family ι Ω}

def impose (off : ∀ i, (i,x i) ∉ U) (f : Regular A U F) (pos : 0 < μ (r.event x ∩ F x)) :
    Cut A x B where
  aux := r.aux ∪ U
  off := by simp [r.off,off]
  event := fun v => r.event v ∩ F v
  reg := joint (larger r.reg Finset.subset_union_left) (larger f Finset.subset_union_right)
  pos := pos
  sub := by
    intro y
    filter_upwards [r.sub y] with z hz
    exact fun h => hz h.1

theorem refine_le (off : ∀ i, (i,x i) ∉ U) (f : Regular A U F)
    (pos : 0 < μ (r.event x ∩ F x)) :
    impose r off f pos ≤ r :=
  ⟨Finset.subset_union_left, fun _ => Eventually.of_forall (fun _ h => h.1)⟩

theorem preserved (fix : Fixed O r) (off : ∀ i, (i,x i) ∉ U) (f : Regular A U F)
    (pos : 0 < μ (r.event x ∩ F x)) (H : Finset ι) :
    seen O (impose r off f pos) H = seen O r H :=
  congrFun (fix _ (refine_le r off f pos)) H

end MRChecks.Patterns
#print axioms MRChecks.Patterns.select
#print axioms MRChecks.Patterns.preserved
