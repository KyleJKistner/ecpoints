import MRField.ProgramChecks

/-! # Only the finite sample and old reports can now fail -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7800000
set_option maxRecDepth 16700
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


local notation "e₀" => half_pos (half_pos he)
local notation "M₀" => W.catalogueAt (QAProbe.Window.catalogue W P build)
local notation "pins" => QAProbe.Window.pointers W hn ht P build
local notation "question₀" => QAProbe.Window.questions W he hn P build (QAProbe.Window.cards W P build)
local notation "polls₀" => W.polling he hn P build (QAProbe.Window.catalogue W P build) question₀

variable (t₀ : W.Blocked he hn (QAProbe.Window.choices W P build)
    (QAProbe.Window.run W he hn ht P label value build n) (fun ink => ink.2.2) z₀)
    (w : I) (cand : trials P W.count q r B w) (v : cand.View)
    (fr : Frame t₀.cut.aux z₀ v.K)
    (left : depth (modules P W.count q r w).left cand.T)
    (right : depth (modules P W.count q r w).right cand.T)

local notation "y₀" => (Sigma.mk w (Sigma.mk cand v) : TrialIndex P W.count q r B)
local notation "test₀" => build w cand
local notation "code₀" => W.codeFor P build y₀
local notation "cards₀" => QAProbe.Window.cards W P build y₀

open MeasureTheory
open scoped MeasureTheory
local notation "idx" => (Sigma.mk w (Sigma.mk cand v) : TrialIndex P W.count q r B)
local notation "shape" => description (L := Alphabet P q r) pal
local notation "ink" => MRChecks.ArrayLaw.Shape.code shape t₀.i
local notation "obs" => Marked.observe W.family e₀ hn menu₀ prog
local notation "U₀" => plans P build idx
local notation "indices₀" => fun (u : Vertex (Fin W.count)) (j : Fin W.count) => ![fr.a j,z₀ j,u j]
local notation "request₀" => QAProbe.Native.Trial.queries cards₀ z₀ fr.a

def SampleValid : Prop :=
  ∀ d₀, W.seq.index (W.family.stage d₀) ≠ 0 →
    ∀ x, Marked.apart W.family e₀ hn menu₀ (Marked.pair fr) d₀ x →
    obs d₀ x ∈ Marked.good fr → obs d₀ x ∈ Marked.painted fr ink →
    obs d₀ x ∈ (shape).B z₀ → obs d₀ x ∈ QAProbe.Record.phase code₀ request₀ 0

def OldValid : Prop :=
  ∀ (u : Vertex (Fin W.count)), (∀ i, z₀ i ≠ u i) → Disjoint (keep fr) (MRChecks.Predicate.tags u) →
    ∀ d₀, W.seq.index (W.family.stage d₀) ≠ 0 →
    ∀ x, Marked.apart W.family e₀ hn menu₀ (indices₀ u) d₀ x →
      obs d₀ x ∈ Slot.known U₀ fr u → obs d₀ x ∈ Slot.tinted U₀ fr ink u →
      Slot.read fr code₀ u (obs d₀ x) ≠ none

include left right in
theorem step_of_valid
    (ex : Exposed t₀ (modules P W.count q r w) (fun g => (P w false).representation g)
        (fun g => (P w true).representation g) (build w) cand v)
    (hz : fr.z = v.z) (ho : fr.o = v.o)
    (smp : W.SampleValid he hn ht P label value build z₀ t₀ w cand v fr)
    (old : W.OldValid he hn ht P label value build z₀ t₀ w cand v fr) :
    Nonempty (MRChecks.Records.Step (t₀.θ : Measure (Records W.count Φ (Alphabet P q r)))
      (tests _ _) p ((shape).B z₀) (t₀.cut.event z₀) (info (tests _ _) z₀ v.K)
        (info (tests _ _) z₀ ↑(insert fr.o v.K))) := by
  letI := finite_V P build idx
  letI := finite_W P build idx
  obtain ⟨proj,rep⟩ := W.all_checks he hn ht P label value build z₀ t₀ w cand v fr left right
  have eq : (U₀).J = v.K.erase fr.z := by rw [hz]
  have sub : ∀ y, t₀.cut.event y ≤ᵐ[(t₀.θ : Measure (Records W.count Φ (Alphabet P q r)))] ink y := by
    intro y
    filter_upwards [t₀.cut.sub y] with ω h
    exact fun hy => (h hy).2
  have size : 2 ≤ v.K.card := (show 2 ≤ W.u+l+4 by omega).trans ex.2.2.1
  have nz : ∀ᶠ d₀ in t₀.g, W.seq.index (W.family.stage d₀) ≠ 0 :=
    (((W.seq.long.comp W.family.grows).eventually (eventually_ge_atTop 1)).filter_mono t₀.le).mono
      fun _ h => Nat.ne_of_gt h
  exact (cards₀).step_of_checks e₀ hn M₀ code₀ prog fr
    (QAProbe.Window.ready W he hn ht P label value build n idx) hz.symm ho.symm eq ex.2.2.2.2
    ink t₀.le t₀.lim ((shape).piece t₀.i) sub t₀.stable
    (MRChecks.ArrayLaw.regular shape (fun σ h =>
      ((W.series he hn menu₀).symmetric prog pal σ h).filter_mono t₀.le) t₀.lim)
    ((shape).closed z₀) size (nz.mono smp) (fun _ h x => congrFun (Arrays.action_eq h) x)
    proj rep (fun u diff dis => nz.mono (old u diff dis))

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.SampleValid
#print axioms MRField.Sampling.Series.Window.OldValid
#print axioms MRField.Sampling.Series.Window.step_of_valid
