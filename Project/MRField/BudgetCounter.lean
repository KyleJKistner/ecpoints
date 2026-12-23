import MRField.ProgramCounter
import MRField.ReserveAll

/-! # Reduction of the field-density statement to the two arithmetic checks -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 10500
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m t d l cap colors q n r R : ℕ} [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {A : Type} {c : Atom (Arch.number k) (p^(m+1)) → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {V : SAV.AbVar k}


namespace Series.Window
open Arrays ChangeLattice QAInterp
attribute [local instance 5000] pieceAdd pieceModule
variable (W : Window s c (fun χ => atLayer V p t (m+1) χ ∧ Ambient.limited V p t (m+1) B R χ)
    (Change.obstacles V p t (m+1)) a b J ε p d (shadeCount V p q) l cap)
    (he : 0 < ε) (hn : 1 < p^(m+1))
    (ht : t ≤ m)
    {I : Type} (P : I → Bool → QADuality.Piece V p t)
    (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → QAInterp.Trace V p t)

open QAProbe QAProbe.Record MRChecks.Layout MRChecks.Tags MRField.FinitePair
variable (build : ∀ w (a : trials P W.count q r B w), a.Test p)
    [Fintype (TrialIndex P W.count q r B)]

local notation "Φ" => Ink V p m t W.count n R q I
local notation "Γ₀" => TrialIndex P W.count q r B
local notation "π" => Coeff.pi p t
local notation "pal" => (fun ink : Φ => Prod.snd (Prod.snd ink))

open MRChecks.Scored MRChecks.ReadStep
variable [Fintype (Ink V p m t W.count n R q I)] [Fintype (Alphabet P q r)]
    (z₀ : Vertex (Fin W.count))
local notation "prog" => QAProbe.Window.run W he hn ht P label value build n
local notation "menu₀" => QAProbe.Window.choices W P build
local notation "requests₀" => QAProbe.Window.catalogue W P build
local notation "elems₀" => QAProbe.Window.cards W P build

def Arithmetic : Prop :=
    ∀ (stage : W.Blocked he hn menu₀ prog pal z₀)
      (w : I) (cand : trials P W.count q r B w) (v : cand.View),
      stage.i.2.1.1 = some w →
      depth (modules P W.count q r w).left cand.T →
      depth (modules P W.count q r w).right cand.T →
      Exposed stage (modules P W.count q r w) (fun g => (P w false).representation g)
        (fun g => (P w true).representation g) (build w) cand v →
      ∀ fr : Frame stage.cut.aux z₀ v.K, fr.z = v.z → fr.o = v.o →
      W.SampleValid he hn ht P label value build z₀ stage w cand v fr ∧
      W.OldValid he hn ht P label value build z₀ stage w cand v fr

theorem violates (odd : 2 < p)
    (clean : ∀ v ∉ s.S, Ambient.Good V p v.resPrime)
    (rule : LabelRule P label value m)
    (prec : W.count ≤ n)
    (hcap : ChangeLattice.cap V p q r ≤ cap)
    (orbit : ∀ w b, Initial.enough π r (B+2) (fun g => (P w b).representation g)) :
    ¬ W.Arithmetic (n := n) he hn ht P label value build z₀ := by
  obtain ⟨stage,w,cand,v,hw,left,right,ex,fr,hz,ho,fail⟩ :=
    W.failed_reading (n := n) he hn ht P label value build z₀ odd clean rule prec hcap orbit
  exact fun ok => fail (ok stage w cand v hw left right ex fr hz ho)

end Series.Window
open ChangeLattice QAInterp MRChecks.Tags
attribute [local instance 5000] pieceAdd pieceModule
variable [Algebra k ℂ] (C : ConstituentsAt V p t) (Z : C.Precision B)
    (W : Series.Window s byOrder (budget_event V p t (m+1) B R)
      (Change.obstacles V p t (m+1)) a b J ε p d (shadeCount V p Z.q) (2*Z.q+2)
        (ChangeLattice.cap V p Z.q Z.r))

def Resolved (he : 0 < ε) (ht : t ≤ m) : Prop :=
  let n := QAInterp.recordingDepth W.count Z.q
  letI := @Fintype.ofFinite _ (C.finite_scenarios W.count Z.q Z.r B)
  letI := @Fintype.ofFinite _ (ink_finite V p m t W.count n R Z.q C.I)
  letI := @Fintype.ofFinite _ (finite_alphabet C.pieces Z.q Z.r)
  W.Arithmetic (n := n) (r := Z.r) he (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)) ht
    C.pieces (C.label m) (C.value m) C.test (fun _ => 0)

theorem unresolved (he : 0 < ε) (ht : t ≤ m) (odd : 2 < p)
    (reserve : ReservedLayer V s Z.q) : ¬ Resolved C Z W he ht := by
  let n := QAInterp.recordingDepth W.count Z.q
  letI := @Fintype.ofFinite _ (C.finite_scenarios W.count Z.q Z.r B)
  letI := @Fintype.ofFinite _ (ink_finite V p m t W.count n R Z.q C.I)
  letI := @Fintype.ofFinite _ (finite_alphabet C.pieces Z.q Z.r)
  exact W.violates (n := n) (r := Z.r) he (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero m)) ht C.pieces (C.label m) (C.value m) C.test (fun _ => 0)
    odd reserve.clean (C.rule m) (by dsimp only [n, recordingDepth]; omega) le_rfl Z.orbit

def AllLayers (V : SAV.AbVar k) (p m : ℕ) [Fact p.Prime]
    (data : ∀ i, ConstituentsAt V p i) (extra : Finset (Site k)) : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {h' : Arch.number k ≤ K}
    (y : Setup h' (p^(m+1))) (t : ℕ) (ht : t ≤ m)
    {B : ℕ} (Z : (data t).Precision B),
    extra ⊆ y.S → ReservedLayer V y Z.q →
    ∀ {a b ε : ℝ} {J R d : ℕ} (he : 0 < ε)
      (W : Series.Window y byOrder (budget_event V p t (m+1) B R)
        (Change.obstacles V p t (m+1)) a b J ε p d (shadeCount V p Z.q) (2*Z.q+2)
          (ChangeLattice.cap V p Z.q Z.r)), Resolved (data t) Z W he ht

theorem question_of_layers (data : ∀ i, ConstituentsAt V p i)
    (odd : 2 < p) (extra : Finset (Site k)) (valid : AllLayers V p m data extra) : QuestionA V p (m+1) := by
  by_contra hf
  obtain ⟨K,hK,h',y,sub,t,ht,B,Z,res,_,_,_,_,_,_,_,ε,he,R,d,windows⟩ :=
    forced_layer V data odd extra hf
  obtain ⟨W⟩ := windows (shadeCount V p Z.q) (2*Z.q+2) (ChangeLattice.cap V p Z.q Z.r)
  exact unresolved (data t) Z W he (Nat.le_of_lt_succ ht) odd res
    (valid y t (Nat.le_of_lt_succ ht) Z sub res he W)

end Sampling
end MRField
#print axioms MRField.Sampling.unresolved
#print axioms MRField.Sampling.question_of_layers
