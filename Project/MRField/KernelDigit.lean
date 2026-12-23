import MRField.KernelLattice

/-! # Reduction of the changed lattice is measured by one additional digit of the original tower -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
namespace MRField.ChangeLattice
open Ambient Orbit Isogeny QAInterp MRChecks.Power SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t b : ℕ} [Fact p.Prime] (N : Candidates A p t b)
local notation "ϖ" => Coeff.pi p t
local notation "R" => Coeff.O p t
local notation "M" => Trace A p t
local notation "D" => delta p t (Geom A)
local notation "Y" => Points p t (Geom A)

local notation "P" => carrier N

def digit : P →+ N.Space where
  toFun x := N.q (x.val.val (b+1))
  map_zero' := N.q.map_zero
  map_add' _ _ := N.q.map_add _ _

theorem digit_killed (x : P) : N.parameter (digit N x) = 0 := by
  change N.parameter (N.q (x.val.val (b+1))) = 0
  rw [N.forward,← pi_smul,x.val.prop.2]
  exact (QuotientAddGroup.eq_zero_iff _).mpr x.prop

theorem digit_zero (x : P) : digit N x = 0 ↔ x ∈ multiples ϖ 1 P := by
  change N.q (x.val.val (b+1)) = 0 ↔ _
  rw [show N.q (x.val.val (b+1)) = 0 ↔ x.val.val (b+1) ∈ N.C from
    QuotientAddGroup.eq_zero_iff _]
  constructor
  · intro hc
    have he : (D^b) (x.val.val (b+1)) = 0 := (level.mem _ _).mp (N.killed hc)
    have hstep (n : ℕ) : (D^n) (x.val.val (n+1)) = x.val.val 1 := by
      induction n with
      | zero => rw [pow_zero];rfl
      | succ n ih => rw [pow_succ D,end_mul,← pi_smul,x.val.prop.2,ih]
    have h₁ := (hstep b).symm.trans he
    let y : M := ⟨fun i => x.val.val (i+1),h₁,fun i => x.val.prop.2 (i+1)⟩
    refine ⟨⟨y,hc⟩,?_⟩
    rw [pow_one]
    exact Subtype.ext (Subtype.ext (funext fun i => (x.val.prop.2 i).symm))
  rintro ⟨y,rfl⟩
  rw [pow_one]
  change ϖ • y.val.val (b+1) ∈ N.C
  rw [y.val.prop.2]
  exact y.prop

theorem digit_action (g : GK k) (x : P) :
    digit N (representation N g x) = (neutral N).action.act g (digit N x) := by
  refine congrArg N.q ?_
  apply Subtype.ext
  funext i
  change (pointAction A k).act g ((x.val.val (b+1)).val i) =
    (pointAction A k).act g ((x.val.val (b+1)).val ((1 : Indices p t)⁻¹ * i))
  rw [inv_one,one_mul]

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.digit_zero
#print axioms MRField.ChangeLattice.digit_action
