import MRField.Release.QAProbeLedgerOccurs
import MRField.Release.QAProbeWorkingFixed

/-! Seen faces are required only on the ordinary directions. A
face through the held coordinate has zero difference and hence
belongs to both integral lattices with no flag at that coordinate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200
namespace QAProbe.Ledger
open MRField MRField.Sampling MRField.Phase QAInterp MRField.ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical
open QAProbe.Native QAProbe.Panel MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
open MRField.Sampling.Series.Window
variable {I : Type} {q n B : ℕ} (P : I → Bool → QADuality.Piece A p t)
    {w : I} (d : trials P l q n B w) (T : d.Test p)
local notation "D₀" => modules P l q n w
open MRField.Arrays
variable {X : Fin l → Type} {Γ : Type} (strip : ∀ i, X i → F.OptionAt i)
    (paint : (∀ j, X j) → Γ) (test : ℕ → List (Sigma X) → Bool)
variable {M N : ℕ} (j : Fin l) (ht : t ≤ m) (E : ByOption F) (Y : F.Matrix M)
    (u v : Fin l → Fin M) (J' : Finset (Fin l))

local notation "z₀" => F.corner Y u
local notation "v₀" => F.corner Y v
variable {F j ht E Y u v J'}

theorem inside_cut {P : QADuality.Piece A p t} {side : Bool} {c₀ : P.lattice}
    {R : Type} [AddCommGroup R] [Module (ZMod p) R]
    {L : Submodule (Coeff.O p t) ↥P.lattice}
    (ρ : MRChecks.Generators.Reduction (p := p) (Coeff.pi p t) L R)
    (Z : ScaledTable F j ht E Y u v J' side P c₀ B N)
    {H : Finset (Fin l)} (hh : H ⊂ insert j J')
    (fit : (column F P side c₀ B ρ).Fits z₀ v₀ H) (g : SAV.GK k) :
    Z.cut.raw g H ∈ L := by
  obtain ⟨x,hx⟩ := fit g
  have eq : Z.cut.raw g H = x.val :=
    P.regular #H ((congrFun (raw_cut F P side c₀ B ρ Z hh) g).symm.trans hx)
  exact eq.symm ▸ x.property

namespace Tables
variable {P d} (Z : Tables F P d j ht E Y u v J' N)
    (z a₀ : ∀ i, X i)
local notation "m₀" => register P (fun y => F.χ (plain F strip y)) paint test m B q n

theorem inside_of_fit {H : Finset (Fin l)} (hh : H ⊂ insert j J')
    (fit : fits F P d T z₀ v₀ H) : Z.Inside H :=
  fun g => ⟨inside_cut T.x Z.first hh fit.1 g,inside_cut T.y Z.second hh fit.2 g⟩

include T in
theorem inside_held (eq : v j = u j) {H : Finset (Fin l)} (hh : H ⊂ insert j J')
    (hit : j ∈ H) : Z.Inside H := by
  have he : F.corner Y v j = F.corner Y u j := congrArg (Y j) eq
  exact Z.inside_of_fit T hh ⟨(primal F P d T).fixed_fit he H hit,
    (dual F P d T).fixed_fit he H hit⟩

include T in
theorem from_flags (lo : plain F strip z = z₀)
    (hi : ∀ i ∈ J', strip i (a₀ i) = v₀ i) (front : ↑J' ⊆ d.B)
    (seen : ∀ H ⊆ J', (m₀).value H z (fun i => a₀ i.val) ∈ d.T H) :
    ∀ H ⊆ J', Z.Inside H := by
  intro H hH
  have occ := Z.occurs T strip paint test (Shape.proper Z.first.cut.out hH) z a₀ lo
    (fun i hi' => hi i (hH hi')) (fun _ h => front (hH h)) (seen H hH)
  exact occ.inside

include T in
theorem all_held (eq : v j = u j) (lo : plain F strip z = z₀)
    (hi : ∀ i ∈ J', strip i (a₀ i) = v₀ i) (front : ↑J' ⊆ d.B)
    (seen : ∀ H ⊆ J', (m₀).value H z (fun i => a₀ i.val) ∈ d.T H) :
    ∀ H ⊂ insert j J', Z.Inside H := by
  intro H hh
  by_cases hit : j ∈ H
  · exact Z.inside_held T eq hh hit
  exact Z.from_flags T strip paint test z a₀ lo hi front seen H
    (fun _ h => (mem_insert.mp (hh.1 h)).resolve_left (fun e => hit (e ▸ h)))

end Tables
end QAProbe.Ledger
#print axioms QAProbe.Ledger.inside_cut
#print axioms QAProbe.Ledger.Tables.inside_of_fit
#print axioms QAProbe.Ledger.Tables.inside_held
#print axioms QAProbe.Ledger.Tables.from_flags
#print axioms QAProbe.Ledger.Tables.all_held
