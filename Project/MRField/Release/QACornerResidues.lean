import MRField.Release.QACornerGood
import OAI.NumberTheory.Transcendence.Arith.Local.Degree

/-! # Finitely many residues under a Frobenius constraint

The elements need not lie in one global extension. A single lift of
geometric Frobenius suffices to bound their possible reductions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6900
namespace QACorner.Good
open MRField.Ambient OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.ShaFiniteness IsLocalRing
open scoped Classical
variable {r : Nat.Primes} (e : Pad r) (g : GQp r.val)
local notation "B" => Qpbar r.val
local notation "R" => res B
local notation "w" => World.fin e

def Disk := {x : ℂ // x ∈ padAlg e ∧ (w).v x ≤ 1 ∧ move e g x = x}

theorem norm_inclusion (x : B) : (w).v (inclusion e x) = ‖x‖ := by
  change ‖e (e.symm (algebraMap B (Cp r) x))‖ = _
  rw [e.apply_symm_apply,norm_algebraMap,norm_one,mul_one]

variable {e g}

def Disk.lift (x : Disk e g) : integers B :=
  let h := inclusion_onto e x.property.1
  ⟨h.choose,show ‖h.choose‖ ≤ 1 by
    rw [← norm_inclusion e,h.choose_spec]
    exact x.property.2.1⟩

theorem Disk.at_lift (x : Disk e g) : inclusion e x.lift.val = x.val :=
  (inclusion_onto e x.property.1).choose_spec

theorem Disk.fixed (x : Disk e g) : g x.lift.val = x.lift.val := by
  apply (inclusion e).injective
  rw [inclusion_move,x.at_lift,x.property.2.2]

open Polynomial in
theorem finiteRoots (S : Type) [Field S] {q : ℕ} (hq : 1 < q) :
    {x : S | x^q = x}.Finite := by
  have ne : (X : S[X])^q - X ≠ 0 := by
    intro h
    have h' := congrArg natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow,natDegree_X] at h'
    exact hq.ne h'.symm
  exact (finite_setOfPred_isRoot ne).subset fun x hx => by
    change x^q = x at hx
    simp [IsRoot,hx]

variable {q : ℕ} (hg : IsGeoFrob g q)

def Disk.reduce (hg : IsGeoFrob g q) (x : Disk e g) : {u : R // u^q = u} :=
  ⟨residue (integers B) x.lift,by
    rw [← map_pow,residue_eq_iff_norm]
    change ‖x.lift.val ^ q - x.lift.val‖ < 1
    simpa only [x.fixed] using hg x.lift.val x.lift.property⟩

theorem Disk.close {x y : Disk e g} (h : x.reduce hg = y.reduce hg) :
    (w).v (x.val - y.val) < 1 := by
  rw [← x.at_lift,← y.at_lift,← map_sub,norm_inclusion]
  exact (residue_eq_iff_norm.mp (congrArg Subtype.val h) : ‖x.lift - y.lift‖ < 1)

end QACorner.Good
#print axioms QACorner.Good.finiteRoots
#print axioms QACorner.Good.Disk.reduce
#print axioms QACorner.Good.Disk.close
