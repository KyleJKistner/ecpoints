import MRField.Release.QAProbeLedgerBook
import MRField.Release.QAProbeNativeOutside

/-! Ramification control for the actual adjusted columns, including
the case in which a character is inactive. The reserve is unchanged
by the size of the joint register or the marked menu. -/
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
variable (P : QADuality.Piece A p t) (side : Bool) (c₀ : P.lattice) (B : ℕ)
    {R : Type} [AddCommGroup R] [Module (ZMod p) R]
    {L : Submodule (Coeff.O p t) ↥P.lattice}
    (ρ : MRChecks.Generators.Reduction (p := p) (Coeff.pi p t) L R)

open MRField.Orbit MRScout
local notation "G₀" => GK (Arch.number k)
local notation "D" => column F P side c₀ B ρ

theorem vanish (z : F.Vertex) (g : SAV.GK k)
    (quiet : QAInterp.Quiet A p g) (he : F.χ z g = 1) :
    (D).val z g = 0 := by
  have val : P.value m side (F.χ z) g = 0 := by
    by_cases act : P.Active m side (F.χ z)
    · obtain ⟨h,hx,_⟩ := P.valid _ _ act
      exact hx.quiet g quiet (signed_one side h g he)
    rw [QADuality.Piece.value,dite_eq_right act]
    rfl
  have rep : P.representation g c₀ = c₀ := Subtype.ext (quiet_rep A _ quiet _)
  change adjusted P side c₀ m B (F.χ z) g = 0
  rw [adjusted]
  split
  · rw [val,rep,signed_one side _ g he,inv_one,map_one,smul_zero,smul_zero,one_smul,zero_sub,
      neg_add_cancel]
  rfl

theorem outside (hs : badPlaces A p ⊆ s.S) (u v : F.Vertex) (I : Finset (Fin l))
    {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (hout : ¬ Panel.faceSupport F u v I (finPlace (Arch.number k) ι))
    {g : G₀} (hg : g ∈ inertiaAt (Arch.number k) ι) :
    (D).coeff u v g I = 0 := by
  have hw : finPlace (Arch.number k) ι ∉ fixed F := fun e => hout (.inl e)
  have hq := good_outside A p hs (w := finPlace (Arch.number k) ι)
    (fun e => hw (.inl e)) q ι rfl g hg
  rw [Column.coeff,← (D).decode_zero #I]
  apply congrArg
  rw [Column.raw,MRChecks.Raw.diff,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro S hS
  rw [Pi.smul_apply,empty_union,vanish F P side c₀ B ρ _ _ hq,smul_zero]
  apply character_at_inertia _ ι _ hg
  apply outside_ram F _ _ hw
  intro i he
  by_cases hi : i ∈ S
  · rw [face,ite_eq_left hi] at he
    exact hout (.inr (.inr ⟨i,(mem_powerset.mp hS) hi,he⟩))
  rw [face,ite_eq_right hi] at he
  exact hout (.inr (.inl ⟨i,he⟩))

end QAProbe.Ledger
#print axioms QAProbe.Ledger.vanish
#print axioms QAProbe.Ledger.outside
