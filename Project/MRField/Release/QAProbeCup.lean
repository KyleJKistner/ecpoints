import MRField.Release.QAProbeDescent

/-! Compatibility of the old reference with the other o-face and
continuous descent of the scalar two-cochain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

open Inflation
namespace Inflation
variable {M N V : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
    [DistribMulAction (GK K) N] {S : FinPlace K → Prop}

def Two (S : FinPlace K → Prop) (C : GK K → GK K → V) : Prop :=
  ∃ b : Quotient S × Quotient S → V, IsLocallyConstant b ∧
    ∀ g h, C g h = b (QuotientGroup.mk g,QuotientGroup.mk h)

theorem cup_two (B : M →+ N →+ V) {x : GK K → M} {y : GK K → N}
    (hy : Crossed y) (dx : Inflated S x) (dy : Inflated S y) :
    Two S (cup B x y) := by
  obtain ⟨r,lr,xr⟩ := dx
  obtain ⟨t,lt,yt⟩ := dy
  refine ⟨fun w => B (r w.1) (t (w.1*w.2) - t w.1),?_,?_⟩
  · have lx : IsLocallyConstant (fun w : Quotient S × Quotient S => r w.1) :=
      lr.comp_continuous continuous_fst
    have ly : IsLocallyConstant (fun w : Quotient S × Quotient S => t (w.1*w.2)) :=
      lt.comp_continuous (continuous_fst.mul continuous_snd)
    exact lx.comp₂ (ly.comp₂ (lt.comp_continuous continuous_fst) (· - ·)) (fun a b => B a b)
  intro a b
  change B (x a) (a • y b) = B (r (QuotientGroup.mk a))
    (t (QuotientGroup.mk (a*b)) - t (QuotientGroup.mk a))
  rw [← xr,← yt,← yt,hy,add_sub_cancel_left]

end Inflation

namespace ReadingPlan.Scaled
variable {P : ReadingPlan A m t W} {v : Fin 3 → F.Vertex} {b : Boxes W}
  {S : P.Scaled F v b} {w : F.Vertex}
  (ext : S.Extra w)

include ext in
theorem Extra.sites :
    P.sites F (face F (v 0) w {P.o}) w = P.sites F (v 0) (alternative F W v b) := by
  funext q
  apply propext
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · constructor <;> rintro ⟨i,hz,ho,he⟩ <;>
      exact ⟨i,hz,ho,by simpa only [face,mem_singleton,ite_eq_right ho] using he⟩
  constructor <;> rintro ⟨i,hi,he⟩
  · exact ⟨i,hi,by rw [← ext.agree i hi]; exact he⟩
  exact ⟨i,hi,by rw [ext.agree i hi]; exact he⟩

include ext in
theorem Extra.cup :
    P.cupAt F (face F (v 0) w {P.o}) w = P.cupAt F (v 0) (alternative F W v b) := by
  funext g h
  apply sum_congr rfl
  intro I hi
  simp only [ext.pair _ _ (mem_powerset.mp hi),ext.pair _ (W.J \ I) sdiff_subset]

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

include ext in
theorem Extra.reference :
    P.reading F (face F (v 0) w {P.o}) w = P.reading F (v 0) (alternative F W v b) := by
  rw [reading,reading,ext.sites,ext.cup]

include ext in
theorem Extra.solvable_iff :
    P.solvable F (face F (v 0) w {P.o}) w ↔ P.solvable F (v 0) (alternative F W v b) := by
  rw [solvable,solvable,ext.sites,ext.cup]

omit act in
theorem Extra.descend {d n : ℕ} {lists : Bool → Fin d → SAV.GK k}
    (ext : S.Extra w) (hs : badPlaces A p ⊆ s.S) (mono : P.Mono F v lists n)
    (prec : P.precision n) (norm : P.Norm F (v 0) P.z)
    (read : ReadsP p P.marks (F.prime (v 0 P.z))) :
    Two (P.sites F (v 0) (alternative F W v b)) (P.cupAt F (v 0) (alternative F W v b)) := by
  obtain ⟨hx,hy⟩ := S.primary hs mono prec norm read ext
  rw [P.cup_eq F _ _ S.T S.models]
  exact cup_two S.T.B (MRChecks.Expansion.crossed S.T.Y.box) hx hy

end ReadingPlan.Scaled
end QAProbe
#print axioms QAProbe.Inflation.cup_two
#print axioms QAProbe.ReadingPlan.Scaled.Extra.sites
#print axioms QAProbe.ReadingPlan.Scaled.Extra.cup
#print axioms QAProbe.ReadingPlan.Scaled.Extra.reference
#print axioms QAProbe.ReadingPlan.Scaled.Extra.solvable_iff
#print axioms QAProbe.ReadingPlan.Scaled.Extra.descend
