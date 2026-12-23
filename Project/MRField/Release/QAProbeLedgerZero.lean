import MRField.Release.QAProbeLedgerCut

/-! At a direction carrying the selected shade, the residual
coefficient of every proper face vanishes at every marked option in
that direction. This uses just the depth of the scored lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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

def selected (E : ByOption F) (n q : ℕ) (z : F.Vertex) (i : Fin l) : Prop :=
  c₀ = multiplier p t side • QAInterp.representative (truncate q
    (Submodule.Quotient.mk (π^B • P.value m side (F.χ z)
      ((E i (z i)).τ (F.prime (z i)))) : Dig π n P.lattice))

variable {F P side c₀ B}
theorem cut_marked (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (a : Fin l) (b : Fin M) :
    T.cut.Marked a b (optionMark F E Y a b)
      (Submodule.Quotient.mk (π^B • P.value m side (F.χ z₀) (optionMark F E Y a (u a))) :
        Dig π n P.lattice) := by
  have h := T.marked a b
  rw [atMarks,atMarks,patch_tau _ _ _ _ apart,patch_tau _ _ _ _ apart] at h
  exact h

variable {q r₀ : ℕ}
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (prec : l + q ≤ n)
    (a₀ : Fin l) (norm : selected F P side c₀ B E n q (F.corner Y u) a₀) (b₀ : Fin M)
include hh apart prec norm

theorem high : T.cut.raw (optionMark F E Y a₀ b₀) H ∈ multiples π q P.lattice := by
  have mark := cut_marked T apart a₀ b₀
  by_cases small : #H ≤ 1
  · exact mark.normalized (by omega : q ≤ n) norm H hh small
  have size : #H ≤ l := by simpa using card_le_univ H
  exact mark.high H hh (by omega : #H + q ≤ n+1)
    (card_pos.mp (by omega)) (fun e => small (by simp [e]))

include T in
theorem zero (depth : multiples π r₀ (↥P.lattice) ≤ L) (cost : r₀ + 1 ≤ q) :
    (D).coeff z₀ v₀ (Arch.group k (optionMark F E Y a₀ b₀)) H = 0 := by
  obtain ⟨x,hx⟩ := weaken π cost (high T hh apart prec a₀ norm b₀)
  let y : L := ⟨π^r₀ • x,depth ⟨_,rfl⟩⟩
  have eq : (D).raw z₀ v₀ H (optionMark F E Y a₀ b₀) =
      π^(#H + (D).h) • (D).inc (π • y) := by
    have hx' : T.cut.raw (optionMark F E Y a₀ b₀) H = π • π^r₀ • x := by
      exact hx.trans ((congrArg (fun r : Coeff.O p t => r • x) (pow_succ' π r₀)).trans
        (mul_smul π (π^r₀) x))
    exact (congrFun (raw_cut F P side c₀ B ρ T hh) (optionMark F E Y a₀ b₀)).trans
      (congrArg (fun z : P.lattice => π^#H • z) hx')
  rw [Column.coeff,MulEquiv.symm_apply_apply]
  exact ((D).decode_eq #H (y := π • y) eq).trans ((D).kill y)

end QAProbe.Ledger
#print axioms QAProbe.Ledger.selected
#print axioms QAProbe.Ledger.cut_marked
#print axioms QAProbe.Ledger.high
#print axioms QAProbe.Ledger.zero
