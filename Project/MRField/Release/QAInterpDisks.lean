import MRField.Release.QAInterpQuiet

/-! Reduction of algebraic coordinates, keeping the two p-adic
realizations distinct until applying the matching identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
namespace QAInterp
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.ShaFiniteness IsLocalRing
open scoped Classical
variable {r : Nat.Primes} {e : Pad r} {ι : qbar →+* Qpbar r.val}
  {g : GQp r.val} {q : ℕ}

abbrev Residue (r : Nat.Primes) := res (Qpbar r.val)

open Polynomial in
theorem finite_digits_of_power (E : Type) [Field E] {q : ℕ} (hq : 1 < q) :
    {x : E | x ^ q = x}.Finite := by
  have h : (X : Polynomial E) ^ q - X ≠ 0 := by
    intro e
    have eq := congrArg natDegree (sub_eq_zero.mp e)
    rw [natDegree_X_pow,natDegree_X] at eq
    exact hq.ne eq.symm
  apply (Polynomial.finite_setOfPred_isRoot h).subset
  intro x hx
  change x ^ q = x at hx
  simp only [Set.mem_ofPred_eq,Polynomial.IsRoot.def,Polynomial.eval_sub,
    Polynomial.eval_pow,Polynomial.eval_X,hx,sub_self]

theorem pad_match_norm (h : Ambient.Matches e ι) (x : qbar) :
    (World.fin e).v x.val = ‖ι x‖ := by
  exact (World.v_fin e x.val).trans
    ((congrArg (fun z : Cp r => ‖z‖) (h x)).trans
      (PadicComplex.norm_extends r.val (ι x)))

theorem residue_fixed {x : integers (Qpbar r.val)} (hg : IsGeoFrob g q)
    (hx : g x.val = x.val) :
    (residue (integers (Qpbar r.val)) x) ^ q = residue _ x := by
  have h : g • x = x := Subtype.ext hx
  have a := hg.res_eq (residue _ x)
  rw [← IsLocalRing.ResidueField.residue_smul,h] at a
  exact a

def reduceAt (h : Ambient.Matches e ι) (x : qbar) (hx : (World.fin e).v x.val ≤ 1) :
    integers (Qpbar r.val) := ⟨ι x,(pad_match_norm h x).symm.trans_le hx⟩

theorem digit_fixed (h : Ambient.Matches e ι) (hg : IsGeoFrob g q)
    (x : qbar) (hx : (World.fin e).v x.val ≤ 1) (hf : Ambient.move e g x.val = x.val) :
    (residue _ (reduceAt h x hx)) ^ q = residue _ (reduceAt h x hx) := by
  apply residue_fixed hg
  have eq : resQ ι g x = x := Subtype.ext ((Ambient.moved e ι h g x).symm.trans hf)
  exact (resQ_apply ι g x).symm.trans (congrArg ι eq)

theorem digit_close (h : Ambient.Matches e ι) (x y : qbar)
    (hx : (World.fin e).v x.val ≤ 1) (hy : (World.fin e).v y.val ≤ 1)
    (eq : residue _ (reduceAt h x hx) = residue _ (reduceAt h y hy)) :
    (World.fin e).v (x.val - y.val) < 1 := by
  have b : ‖ι x - ι y‖ < 1 := residue_eq_iff_norm.mp eq
  rw [← map_sub,← pad_match_norm h] at b
  exact b

end QAInterp
#print axioms QAInterp.pad_match_norm
#print axioms QAInterp.digit_fixed
#print axioms QAInterp.digit_close
