import MRField.TrialIndex

/-! # A single program for all candidate arithmetic experiments -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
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
    (request : ℕ → TrialIndex P W.count q r B → Catalogue L)
    (ask : ∀ d₀ i, Question (plans P build i) →
      QAProbe.Record.Triple ((W.series he hn (W.menuAt request)).X d₀) → Prop)
    (marks : W.MarkChoices hn (W.menuAt request) ht)

local notation "Φ" => Ink V p m t W.count n R q I
local notation "Γ₀" => TrialIndex P W.count q r B
local notation "X" => W.series he hn (W.menuAt request)
local notation "U" => plans P build
local notation "π" => Coeff.pi p t
local notation "pal" => (fun ink : Φ => Prod.snd (Prod.snd ink))

def polling (d₀ : ℕ) : ℕ → List (Sigma ((X).X d₀)) → Bool := by
  letI : ∀ i, Module.Finite (ZMod p) (plans P build i).V := finite_V P build
  letI : ∀ i, Module.Finite (ZMod p) (plans P build i).W := finite_W P build
  exact W.recordAll he hn (plans P build) request ask d₀

def codeFor (i : Γ₀) : Question (plans P build i) ↪ ℕ := by
  letI : ∀ i, Module.Finite (ZMod p) (plans P build i).V := finite_V P build
  letI : ∀ i, Module.Finite (ZMod p) (plans P build i).W := finite_W P build
  exact encodeOne (plans P build) i

abbrev samplingProgram (n : ℕ) :=
  W.combined he hn (W.menuAt request) ht P label value marks (W.polling he hn P build request ask) n r

theorem stored_at (n d₀ : ℕ) (i : Γ₀) :
    Stores (W.codeFor P build i) (ask d₀ i)
      (W.samplingProgram he hn ht P label value build request ask marks n d₀) := by
  letI : ∀ i, Module.Finite (ZMod p) (plans P build i).V := finite_V P build
  letI : ∀ i, Module.Finite (ZMod p) (plans P build i).W := finite_W P build
  exact W.recordAll_stores he hn (plans P build) request ask d₀ _ rfl i

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.stored_at
