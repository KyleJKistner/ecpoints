import MRField.Release.QAProbeLedgerBook
import MRField.Release.QAProbeLedgerImage

/-! The actual host register reads exactly the pair of residual
cochains at a single common Galois element. No occurrence or
containment hypothesis on the face is needed for decoding. -/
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
local notation "c₀" => offset (P w) q d.c false
local notation "c₁" => offset (P w) q d.c true
open MRField.Arrays
variable {X : Fin l → Type} {Γ : Type} (strip : ∀ i, X i → F.OptionAt i)
    (paint : (∀ j, X j) → Γ) (test : ℕ → List (Sigma X) → Bool)
    (H : Finset (Fin l)) (z v : ∀ i, X i)

local notation "z₀" => plain F strip z
local notation "v₀" => plain F strip v
local notation "m₀" => register P (fun y => F.χ (plain F strip y)) paint test m B q n
local notation "s₀" => MRField.Arrays.Marking.value m₀ H z (fun i => v i.val)
local notation "X₁" => integral F (P w false) false c₀ B T.x z₀ v₀ H
local notation "Y₁" => integral F (P w true) true c₁ B T.y z₀ v₀ H

variable (fit : fits F P d T (plain F strip z) (plain F strip v) H)
include fit

theorem actual :
    (D₀).pairs d.c H s₀ = FinitePair.decode (FinitePair.encode π n
      (fun g => (X₁ g).val) (fun g => (Y₁ g).val)) := by
  exact congrArg₂
    (fun (x : SAV.GK k → (P w false).lattice) (y : SAV.GK k → (P w true).lattice) =>
      FinitePair.decode (FinitePair.encode π n x y))
    (divides F (P w false) false c₀ B T.x H strip z v fit.1)
    (divides F (P w true) true c₁ B T.y H strip z v fit.2)

theorem inside (g : GK (Arch.number k)) :
    entry F P d T z₀ v₀ g H ∈ T.read H s₀ := by
  obtain ⟨g,rfl⟩ := (Arch.group k).surjective g
  have h := present (x := X₁) (y := Y₁) T (actual F P d T strip paint test H z v fit) g
  have eq : (T.x.val (X₁ g),T.y.val (Y₁ g)) = entry F P d T z₀ v₀ (Arch.group k g) H :=
    Prod.ext (digit F (P w false) false c₀ B T.x z₀ v₀ H fit.1 g)
      (digit F (P w true) true c₁ B T.y z₀ v₀ H fit.2 g)
  exact eq ▸ h

theorem recovered (left : MRChecks.Scored.depth (D₀).left d.T)
    (right : MRChecks.Scored.depth (D₀).right d.T) :
    T.read H s₀ = Set.range (fun g => entry F P d T z₀ v₀ g H) := by
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨g,rfl⟩ := Set.ext_iff.mp
      (image (x := X₁) (y := Y₁) T (actual F P d T strip paint test H z v fit) left right) y |>.mp hy
    exact ⟨Arch.group k g,Prod.ext
      (digit F (P w false) false c₀ B T.x z₀ v₀ H fit.1 g).symm
      (digit F (P w true) true c₁ B T.y z₀ v₀ H fit.2 g).symm⟩
  rintro _ ⟨g,rfl⟩
  exact inside F P d T strip paint test H z v fit g

end QAProbe.Ledger
#print axioms QAProbe.Ledger.actual
#print axioms QAProbe.Ledger.inside
#print axioms QAProbe.Ledger.recovered
