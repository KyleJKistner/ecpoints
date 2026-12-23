import MRField.Release.QAProbeLedgerOccurs
import MRField.Release.QAProbeWorkingReverse

/-! In the two-mark surface the seen flag goes from the displayed
point back to the anchor. The sign on that flag is simultaneous on
the two columns and is a unit in each of the two scored lattices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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

theorem undo {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {L : Submodule R V} {x : V} (n : ℕ) (h : (-1:ℤ)^n • x ∈ L) : x ∈ L := by
  have mem := L.toAddSubgroup.zsmul_mem h ((-1:ℤ)^n)
  rw [smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at mem
  exact mem

section
variable (P : QADuality.Piece A p t) (side : Bool) (c₀ : P.lattice) (B : ℕ)
    {R : Type} [AddCommGroup R] [Module (ZMod p) R]
    {L : Submodule (Coeff.O p t) ↥P.lattice}
    (ρ : MRChecks.Generators.Reduction (p := p) (Coeff.pi p t) L R)

local notation "D" => column F P side c₀ B ρ
variable {M n : ℕ} {j : Fin l} {ht : t ≤ m} {E : ByOption F} {Y : F.Matrix M}
    {u v : Fin l → Fin M} {J' : Finset (Fin l)}
    (T : ScaledTable F j ht E Y u v J' side P c₀ B n)
    {H : Finset (Fin l)} (hh : H ⊂ insert j J')

local notation "z₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "G₀" => matrixGrid F j ht Y

include hh

theorem backwards_cut :
    (D).raw (face F z₀ v₀ H) z₀ H =
      π^#H • ((-1:ℤ)^#H • fun g => T.cut.raw g H) := by
  have eq : (D).raw (face F z₀ v₀ H) z₀ H = (-1:ℤ)^#H • (D).raw z₀ v₀ H := by
    apply Native.Reverse.diff_eq
    intro A ha
    apply congrArg (D).val
    funext i
    by_cases hi : i ∈ A
    · simp [Panel.face,hi]
    by_cases hi' : i ∈ H <;> simp [Panel.face,hi,hi']
  exact eq.trans ((congrArg (fun f : SAV.GK k → P.lattice => (-1:ℤ)^#H • f)
    (raw_cut F P side c₀ B ρ T hh)).trans (smul_comm _ _ _))

variable {X : Fin l → Type} (strip : ∀ i, X i → F.OptionAt i) (z w : ∀ i, X i)

include ρ in
theorem reverse_record (lo : plain F strip z = face F z₀ v₀ H) (hi : ∀ i ∈ H, strip i (w i) = z₀ i) :
    FinitePair.coefficient π (fun a => adjusted P side c₀ m B (F.χ (plain F strip a)))
      H z (fun i => w i.val) = (-1:ℤ)^#H • (fun g => T.cut.raw g H) := by
  apply FinitePair.coefficient_eq P.regular _ _ _ _
    (fun S => adjusted P side c₀ m B (F.χ (face F (face F z₀ v₀ H) z₀ S))) _ _
    (backwards_cut F P side c₀ B ρ T hh)
  intro S hs
  rw [vertex F H strip z w hs,lo]
  have same : face F (face F z₀ v₀ H) (plain F strip w) S = face F (face F z₀ v₀ H) z₀ S := by
    funext i
    by_cases h : i ∈ S
    · simp [face,plain,h,hi i (hs h)]
    simp [face,h]
  rw [same]

end

open MRField.Sampling.Series.Window
variable {I : Type} {q n B : ℕ} (P : I → Bool → QADuality.Piece A p t)
    {w : I} (d : trials P l q n B w) (T : d.Test p)
local notation "D₀" => modules P l q n w
local notation "c₀" => offset (P w) q d.c false
local notation "c₁" => offset (P w) q d.c true
open MRField.Arrays
variable {X : Fin l → Type} {Γ : Type} (strip : ∀ i, X i → F.OptionAt i)
    (paint : (∀ j, X j) → Γ) (test : ℕ → List (Sigma X) → Bool)
variable {M N : ℕ} (j : Fin l) (ht : t ≤ m) (E : ByOption F) (Y : F.Matrix M)
    (u v : Fin l → Fin M) (J' : Finset (Fin l))

namespace Tables
variable {F P d j ht E Y u v J'} (Z : Tables F P d j ht E Y u v J' N)
    {H : Finset (Fin l)} (hh : H ⊂ insert j J') (z a₀ : ∀ i, X i)

local notation "m₀" => register P (fun y => F.χ (plain F strip y)) paint test m B q n
local notation "s₀" => MRField.Arrays.Marking.value m₀ H z (fun i => a₀ i.val)
local notation "z₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "G₀" => SAV.GK k

include hh T in
theorem backwards (lo : plain F strip z = face F z₀ v₀ H)
    (hi : ∀ i ∈ H, strip i (a₀ i) = z₀ i)
    (front : ↑H ⊆ d.B) (seen : s₀ ∈ d.T H) : Z.Inside H := by
  have occ : (D₀).Occurs d.T d.c d.B H s₀
      ((-1:ℤ)^#H • fun g => Z.first.cut.raw g H)
      ((-1:ℤ)^#H • fun g => Z.second.cut.raw g H) := by
    refine ⟨front,seen,?_⟩
    exact congrArg₂
      (fun (x : SAV.GK k → (P w false).lattice) (y : SAV.GK k → (P w true).lattice) =>
        FinitePair.decode (FinitePair.encode π n x y))
      (reverse_record F (P w false) false c₀ B T.x Z.first hh strip z a₀ lo hi)
      (reverse_record F (P w true) true c₁ B T.y Z.second hh strip z a₀ lo hi)
  intro g
  exact ⟨undo #H (occ.inside g).1,undo #H (occ.inside g).2⟩

end Tables
end QAProbe.Ledger
#print axioms QAProbe.Ledger.undo
#print axioms QAProbe.Ledger.backwards_cut
#print axioms QAProbe.Ledger.reverse_record
#print axioms QAProbe.Ledger.Tables.backwards
