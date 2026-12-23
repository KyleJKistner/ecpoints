import MRField.Release.QAProbeValid
import MRField.Release.QAProbeTwin
import MRField.Release.QAProbeSelector

/-! A single old reference on a pair of unmarked vertices. Its cup can
be computed from residual functions alone, using crossedness in place of
a separately chosen action on the second polynomial. The solution is
chosen via the §6 canonical selector, with the old support and cup as its
only inputs. Existence of the descended primitive is a §6 input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Inflation Panel
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

structure ReadingPlan (A : SAV.AbVar k) (m t : ℕ) (W : Plan p l Λ) where
  z : Fin l
  o : Fin l
  z_out : z ∉ W.J
  o_out : o ∉ W.J
  diff : z ≠ o
  ht : t ≤ m
  marks : Marks k
  red : Reductions A t W

namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) (anchor alt : F.Vertex)

abbrev pair := P.red.pair F P.z P.ht anchor alt

/-- The two test coordinates are excluded even on the anchor side. -/
def sites (w : Site k) : Prop :=
  w ∈ fixed F ∨ (∃ i, i ≠ P.z ∧ i ≠ P.o ∧ F.prime (anchor i) = w) ∨
    (∃ i ∈ W.J, F.prime (alt i) = w)

theorem sites_le (w : Site k) (hw : P.sites F anchor alt w) :
    faceSupport F anchor alt W.J w := by
  rcases hw with h|⟨i,_,_,h⟩|h
  · exact .inl h
  · exact .inr (.inl ⟨i,h⟩)
  exact .inr (.inr h)

theorem test_out {i : Fin l} (hi : i = P.z ∨ i = P.o) (u : F.OptionAt i) :
    ¬ P.sites F anchor alt (F.prime u) := by
  rintro (h|⟨j,hz,ho,hj⟩|⟨j,h,hj⟩)
  · exact prime_out F u h
  · have he : j = i := direction F (anchor j) u (congrArg FinPlace.resPrime hj)
    exact hi.elim (fun e => hz (he.trans e)) (fun e => ho (he.trans e))
  have he : j = i := direction F (alt j) u (congrArg FinPlace.resPrime hj)
  rcases hi with e|e
  · exact P.z_out (he.trans e ▸ h)
  exact P.o_out (he.trans e ▸ h)

/-- The appearance of g*h is essential. It recovers g acting on Y(h). -/
def cupAt (g h : G₀) : ZMod p :=
  MRChecks.Local.top (β W) W.J (fun H => (P.pair F anchor alt g H).1)
    (fun H => (P.pair F anchor alt (g*h) H).2 - (P.pair F anchor alt g H).2)

abbrev Models (T : Twin G₀ (Coeff.pi p t) P.z W) : Prop :=
  ∀ g H, H ⊆ W.J → T.pair g H = P.pair F anchor alt g H

theorem cup_eq (T : Twin G₀ (Coeff.pi p t) P.z W) (he : P.Models F anchor alt T) :
    P.cupAt F anchor alt = T.oldCup := by
  funext g h
  rw [cupAt,Twin.oldCup,cup,T.product_eq,MRChecks.Local.top,MRChecks.Local.top]
  apply sum_congr rfl
  intro H hh
  have e : W.J \ H ⊆ W.J := sdiff_subset
  simp only [← he _ _ (mem_powerset.mp hh),← he _ _ e,Twin.pair,Side.read,Box.coord,
    ite_eq_left (mem_powerset.mp hh),ite_eq_left e,Side.cochain,MRChecks.Expansion.crossed T.Y.box g h,
    map_add,add_sub_cancel_left]

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

def solvable : Prop :=
  ∃ b, Solves (Inflated (P.sites F anchor alt)) (P.cupAt F anchor alt) b

/-- Defined even before testing feasibility. Its only choices are those
of the host selector for a fixed support and scalar cup. -/
def reading : G₀ → ZMod p :=
  Inflation.chosen (k := k) (P.sites F anchor alt) (P.cupAt F anchor alt)

theorem solved (ok : P.solvable F anchor alt) :
    Solves (Inflated (P.sites F anchor alt)) (P.cupAt F anchor alt) (P.reading F anchor alt) :=
  Inflation.chosen_solves (k := k) _ _ ok

theorem equation (T : Twin G₀ (Coeff.pi p t) P.z W) (he : P.Models F anchor alt T)
    (ok : P.solvable F anchor alt) :
    ∀ g h, d1 (P.reading F anchor alt) g h = T.oldCup g h := by
  rw [← P.cup_eq F anchor alt T he]
  exact (P.solved F anchor alt ok).2

theorem from_solution (T : Twin G₀ (Coeff.pi p t) P.z W) (he : P.Models F anchor alt T)
    (b : G₀ → ZMod p) (lc : IsLocallyConstant b)
    (right : ∀ t ∈ inertiaSet (P.sites F anchor alt), ∀ g, b (g*t) = b g)
    (db : ∀ g h, d1 b g h = T.oldCup g h) : P.solvable F anchor alt := by
  unfold solvable
  rw [P.cup_eq F anchor alt T he]
  exact ⟨b,of_right lc right,db⟩

/-- Even the choice of a primitive is unchanged by unused alternatives. -/
theorem reading_agree (alt' : F.Vertex) (h : ∀ i ∈ W.J, alt i = alt' i) :
    P.reading F anchor alt = P.reading F anchor alt' := by
  have es : P.sites F anchor alt = P.sites F anchor alt' := by
    funext w
    apply propext
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    constructor <;> rintro ⟨i,hi,he⟩
    · exact ⟨i,hi,(h i hi) ▸ he⟩
    exact ⟨i,hi,(h i hi).symm ▸ he⟩
  have ep (g) (H : Finset (Fin l)) (hh : H ⊆ W.J) :
      P.pair F anchor alt g H = P.pair F anchor alt' g H :=
    P.red.pair_agree F _ _ _ _ _ _ _ fun i hi => h i (hh hi)
  have eu : P.cupAt F anchor alt = P.cupAt F anchor alt' := by
    funext g h
    apply sum_congr rfl
    intro H hh
    simp only [ep _ _ (mem_powerset.mp hh),ep _ (W.J \ H) sdiff_subset]
  rw [reading,reading,es,eu]

end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.sites_le
#print axioms QAProbe.ReadingPlan.test_out
#print axioms QAProbe.ReadingPlan.cup_eq
#print axioms QAProbe.ReadingPlan.solved
#print axioms QAProbe.ReadingPlan.equation
#print axioms QAProbe.ReadingPlan.from_solution
#print axioms QAProbe.ReadingPlan.reading_agree
