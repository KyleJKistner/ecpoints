import MRField.ReserveAll
import MRField.Release.QACornerReserve

/-! The one reserve chosen by the host gives both local depths
needed by the pair on every panel, even at a smaller depth. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 6800
namespace QAProbe.Ledger
open MRField MRField.Sampling QAInterp ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open MRField.Auxiliary
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {V : SAV.AbVar k}
    {p m t B q : ℕ} [hp : Fact p.Prime]
    {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))}

theorem ready (ok : ReservedLayer V s q) {n : ℕ} (hn : n ≤ 2*q+2) :
    QACorner.Ready V s n := by
  refine ⟨fun v hv => ⟨ok.sound v hv,ok.frobenius v hv⟩,?_⟩
  obtain ⟨d,hd,fix⟩ := ok.split
  intro g hg
  have h₀ : QACorner.Kummer.splitAt V p d ((Arch.group k).symm g) :=
    fix _ (by rwa [MulEquiv.apply_symm_apply])
  change QACorner.Kummer.splitAt V p n ((Arch.group k).symm g)
  intro x hx
  apply h₀
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (hn.trans hd)
  rw [ha,add_comm,pow_add,mul_smul,hx,smul_zero]

variable [Algebra k ℂ] {C : ConstituentsAt V p t}
    (Z : C.Precision B) (w : C.I)

theorem prepared (ok : ReservedLayer V s Z.q) :
    QACorner.Ready V s (1 + max ((C.proj w).l + (Z.r+1)) ((C.proj w).l + C.dualCost Z.r w)) := by
  apply ready ok
  have := Z.left_room w
  have := Z.right_room w
  omega

end QAProbe.Ledger
#print axioms QAProbe.Ledger.ready
#print axioms QAProbe.Ledger.prepared
