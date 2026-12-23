import MRField.Release.QAProbeOldFace

/-! Reanchoring a divided old coefficient along one further option.
This identity is integral, before any residual coordinate or choice of
lattice. The extra direction may be the unused direction o. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Interpolation MRChecks.Power MRChecks.Raw
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}

variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)

namespace Panel
variable (j : Fin l) (ht : t ≤ m) (side : Bool) (c₀ : Trace A p t)

variable (u v : F.Vertex) {B H : Finset (Fin l)} {o : Fin l}

abbrev vertices (g : GK (Arch.number k)) (S : Finset (Fin l)) :=
  representative F j ht side c₀ (face F u v S) ((Arch.group k).symm g)

def Integral (B : Finset (Fin l)) : Prop :=
  ∀ g H, H ⊆ B → diff (vertices F j ht side c₀ u v g) ∅ H ∈
    multiples (Coeff.pi p t) #H (Trace A p t)

theorem from_eval (X : GK (Arch.number k) → Finset (Fin l) → Trace A p t)
    (evals : ∀ g S, S ⊆ B → eval (Coeff.pi p t) (X g) S =
      vertices F j ht side c₀ u v g S) :
    Integral F j ht side c₀ u v B := by
  intro g H hh
  refine ⟨X g H,?_⟩
  rw [← diff_of_eval (Coeff.pi p t) (X g) H]
  unfold diff
  apply sum_congr rfl
  intro S hs
  rw [empty_union,evals g S ((mem_powerset.mp hs).trans hh)]

theorem grid_integral (Y : F.Matrix M) (a b : Fin l → Fin M)
    (X : SAV.GK k → Finset (Fin l) → Trace A p t)
    (evals : ∀ g S, S ⊆ B → eval (Coeff.pi p t) (X g) S =
      shiftedPoint A (matrixGrid F j ht Y) a b side c₀ S g) :
    Integral F j ht side c₀ (F.corner Y a) (F.corner Y b) B := by
  apply from_eval _ _ _ _ _ _ _ (fun g => X ((Arch.group k).symm g))
  intro g S hs
  rw [evals _ _ hs,vertices,grid_face]
  rfl

variable {F j ht side c₀ u v}

theorem Integral.exact (ok : Integral F j ht side c₀ u v B) (g : GK (Arch.number k))
    (h : H ⊆ B) :
    diff (vertices F j ht side c₀ u v g) ∅ H =
      Coeff.pi p t ^ #H • oldCoeff F j ht side c₀ u v g H :=
  (unscale_eq #H _ (ok g H h)).symm

theorem Integral.eval (ok : Integral F j ht side c₀ u v B) (g : GK (Arch.number k))
    (h : H ⊆ B) :
    MRChecks.Interpolation.eval (Coeff.pi p t) (oldCoeff F j ht side c₀ u v g) H =
      vertices F j ht side c₀ u v g H := by
  have e := reconstruct (vertices F j ht side c₀ u v g) ∅ H (by simp)
  rw [empty_union] at e
  rw [← e]
  exact sum_congr rfl fun S hs => (ok.exact g ((mem_powerset.mp hs).trans h)).symm

theorem Integral.reanchor (ok : Integral F j ht side c₀ u v B)
    (g : GK (Arch.number k)) (sub : insert o H ⊆ B) (out : o ∉ H) :
    oldCoeff F j ht side c₀ (face F u v {o}) v g H =
      oldCoeff F j ht side c₀ u v g H +
        Coeff.pi p t • oldCoeff F j ht side c₀ u v g (insert o H) := by
  let X := vertices F j ht side c₀ u v g
  have sw : diff (vertices F j ht side c₀ (face F u v {o}) v g) ∅ H = diff X {o} H := by
    unfold diff
    apply sum_congr rfl
    intro S _
    have ee : face F (face F u v {o}) v S = face F u v ({o} ∪ S) := by
      funext i
      by_cases hi : i ∈ S <;> simp [face,hi]
    simp only [empty_union,X,vertices,ee]
  have eq := step X ∅ H o out
  rw [ok.exact g sub,ok.exact g ((subset_insert _ _).trans sub),card_insert_of_notMem out,
    pow_succ (Coeff.pi p t) #H,mul_smul] at eq
  change unscale _ (diff (vertices F j ht side c₀ (face F u v {o}) v g) ∅ H) = _
  rw [sw]
  refine Eq.trans (congrArg (unscale #H) ?_) (unscale_mul #H _)
  rw [smul_add]
  exact sub_eq_iff_eq_add'.mp eq.symm

end Panel
end QAProbe
#print axioms QAProbe.Panel.from_eval
#print axioms QAProbe.Panel.grid_integral
#print axioms QAProbe.Panel.Integral.exact
#print axioms QAProbe.Panel.Integral.eval
#print axioms QAProbe.Panel.Integral.reanchor
