import MRField.Release.QAProbeTags
import MRChecks.Observed

/-! A finite alphabet for the complete phase and the old joint observation.
The empty report records infeasibility. Its decoded span is bottom,
which never passes the joint test for a winning plan. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace QAProbe.Record
open MRField.Arrays MRChecks.Layout MRChecks.Directions
open MRChecks.Relabel MRChecks.Tags Finset Filter
open scoped Classical

variable {p l : ℕ} [Fact p.Prime] {Γ Λ : Type} {W : Plan p l Λ}

abbrev Report (W : Plan p l Λ) := Option (Observation W)
abbrev Question (W : Plan p l Λ) := ZMod p ⊕ Report W

def joint : Report W → Observation W
  | .none => ⊥
  | .some V => V

theorem wins_ne_bot {t : MRChecks.Scored.Table l Λ} (win : wins W t)
    (H : Observation W) (det : MRChecks.Joint.isolates (U W t) H) : H ≠ ⊥ := by
  rintro rfl
  obtain ⟨j,u,hu,v,_,h⟩ := win (fun _ => false)
  have e := Submodule.mem_bot (R := ZMod p) (M := MRChecks.Layout.Vector W) |>.mp
    (det _ u hu)
  have hz : u = 0 := by
    simpa only [Pi.single_eq_same,Pi.zero_apply] using congrFun e (left (fun _ => false) j)
  exact h (by rw [hz,map_zero];rfl)

def decode (b : Report W → Bool) : Report W :=
  if h : ∃ i, b i = true then h.choose else none

theorem decode_unique (b : Report W → Bool) (i : Report W)
    (h : ∀ j, b j = true ↔ i = j) : decode b = i := by
  have hv : ∃ j, b j = true := ⟨i,(h i).mpr rfl⟩
  rw [decode,dite_eq_left hv]
  exact ((h _).mp hv.choose_spec).symm

variable (code : Question W ↪ ℕ) (u : Tags l)

def phase (d : ZMod p) : Set (Records l Γ Λ) := bit (code (.inl d)) u

def report (ω : Records l Γ Λ) : Report W :=
  decode (fun i => (ω (query (code (.inr i)) (lines u))).bit)

theorem phase_test (d : ZMod p) :
    phase (Γ := Γ) code u d ∈ tests _ _ (mask u) := test_bit _ _

theorem report_agree {ω ω' : Records l Γ Λ} (h : Agree (mask u) ω ω') :
    report code u ω = report code u ω' := by
  apply congrArg decode
  funext i
  exact congrArg Output.bit (h (query (code (.inr i)) (lines u)) (Finset.Subset.refl _))

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]

theorem finite_observation (W : Plan p l Λ)
    [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] : Finite (Observation W) := by
  have : Finite W.V := Module.finite_of_finite (ZMod p)
  have : Finite W.W := Module.finite_of_finite (ZMod p)
  exact Finite.of_injective (fun S : Observation W => (S : Set (MRChecks.Layout.Vector W)))
    SetLike.coe_injective

abbrev reportType (W : Plan p l Λ) [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] :
    Fintype (Report W) := by
  have := finite_observation W
  exact Fintype.ofFinite _

def numbering (W : Plan p l Λ) [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] :
    Question W ↪ ℕ :=
  let _ := reportType W
  (Fintype.equivFin (Question W)).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

theorem report_lc : IsLocallyConstant (report (Γ := Γ) code u) := by
  have := finite_observation W
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro ω
  have hv (i : Report W) : ∀ᶠ w : Records l Γ Λ in nhds ω,
      w (query (code (.inr i)) (lines u)) = ω (query (code (.inr i)) (lines u)) :=
    (IsLocallyConstant.of_discrete (id : Output Γ Λ → Output Γ Λ)).comp_continuous
      (show Continuous (fun w : Records l Γ Λ => w (query (code (.inr i)) (lines u))) from continuous_apply _) |>.eventually_eq ω
  filter_upwards [eventually_all.mpr hv] with w hw
  exact congrArg decode (funext fun i => congrArg Output.bit (hw i))

theorem report_clopen (i : Report W) :
    IsClopen {ω : Records l Γ Λ | report code u ω = i} :=
  (report_lc code u).isClopen_fiber i

theorem report_test (P : Report W → Prop) :
    {ω : Records l Γ Λ | P (report code u ω)} ∈ tests _ _ (mask u) := by
  have lc := report_lc (Γ := Γ) code u
  refine ⟨⟨isOpen_compl_iff.mp (lc {i | ¬ P i}),lc {i | P i}⟩,?_⟩
  intro x y he
  change P _ ↔ P _
  rw [report_agree code u he]

end QAProbe.Record
#print axioms QAProbe.Record.wins_ne_bot
#print axioms QAProbe.Record.decode_unique
#print axioms QAProbe.Record.phase_test
#print axioms QAProbe.Record.report_agree
#print axioms QAProbe.Record.finite_observation
#print axioms QAProbe.Record.numbering
#print axioms QAProbe.Record.report_lc
#print axioms QAProbe.Record.report_clopen
#print axioms QAProbe.Record.report_test
