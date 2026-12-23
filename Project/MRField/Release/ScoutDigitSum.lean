import MRField.Release.ScoutDigitCup
import MRField.Release.ScoutAcross
import MRField.Release.ScoutUnitClean

/-!
# Reciprocity directly from the missing-corner cochain equations

If the first level is killed by p, some p-power kills every term.
We do not need the ramification index to run this part of the argument.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7200
namespace MRScout.Digit
open MRField MRScout.Tower MRScout.Reduction MRScout.Scalar
open MRChecks.Cochains MRField.Arch ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift
open Function Filter Topology
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {D : AddMonoid.End M} {F : AddMonoid.End N}
  {r c p : ℕ} [Fact p.Prime]
local notation "U" => (AlgebraicClosure K)ˣ
local notation "G" => SAV.GK K
local notation "χ" => MonoidHom.comp (tateLine (number K) p) (MulEquiv.toMonoidHom (group K))
local notation "σ" => spin (F := K) (L := AlgebraicClosure K)
variable {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P F c)
  (h : ∀ x : level D r, p • x = 0)

  {α : DiscreteAction (SAV.GK K) M} {β : DiscreteAction (SAV.GK K) N}
  (L : α.stable D) (H : β.stable F) {n : ℕ}
  (δ : SAV.GK K → level D (r+n)) (y : SAV.GK K → level F (r+n))
  (b : SAV.GK K → SAV.GK K → ZMod p)
local notation "ρ" => level.action (r+n) H
open MRScout.UnitGlobal MRScout.UnitLocal ECPoints.Global.Procyclic.Relative

omit [Fact p.Prime] in
include h in
theorem high (hr : 0 < r) (n : ℕ) (x : level D (r+n)) : p^(n+1) • x = 0 := by
  induction n with
  | zero => simpa using h x
  | succ n ih =>
    have e : (D^(r+n+1)) x.val = 0 := x.property
    have e' : (D^1) ((D^(r+n)) x.val) = 0 := by
      rw [← end_mul,← pow_add,Nat.add_comm,e]
    have k : p • (D^(r+n)) x.val = 0 :=
      congrArg Subtype.val (h ⟨_,Tower.up hr e'⟩)
    have hp : (D^(r+n)) (p • x.val) = 0 := by rw [map_nsmul,k]
    have hl : p^(n+1) • (p • x.val) = 0 :=
      congrArg Subtype.val (ih ⟨_,hp⟩)
    rw [pow_succ p (n+1),mul_smul]
    exact Subtype.ext hl

def Equations : Prop :=
  letI := units σ
  letI := scale χ
  letI := action (level.action (r+n) L)
  letI := action (level.action (r+n) H)
  letI := action (level.action r H)
  IsLocallyConstant δ ∧ IsLocallyConstant y ∧ IsLocallyConstant (uncurry b) ∧
  Equivariant G (pair f (r+n)) ∧ Crossed y ∧ ∃ a : G → G → level D r,
    (∀ g t, d1 δ g t = inject D r n (a g t)) ∧
    (∀ g t u, d2 b g t u = Residue.add f h (a g t) ((g*t) • level.reduce F r n (y u)))

variable (S : Set (FinPlace (number K))) [Fintype S] (odd : 2 < p) (w : Terms S p)
local notation "z" => Across.archive (corrected f H δ y b)

theorem sum (hr : 0 < r) (eqs : Equations f h L H δ y b)
    (atS : ∀ v : S, compares (pointAt v.val) z (w v).val)
    (off : ∀ v ∉ S, unramified (pointAt v) z) :
    ∑ v : S, score S odd w v = 0 := by
  obtain ⟨ld,ly,lb,e,hy,a,hd,hb⟩ := eqs
  exact sum_unramified S odd (n+1) z
    (Across.lc (lc f H δ y b ld ly lb))
    (Across.cycle (closed f h L H δ y b e hy a hd hb))
    (Across.kills (kills f H δ y b (n+1) (Nat.succ_pos n) (high h hr n))) w atS off

end MRScout.Digit
#print axioms MRScout.Digit.high
#print axioms MRScout.Digit.sum

