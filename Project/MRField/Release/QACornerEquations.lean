import MRField.Release.QACornerArithmetic
import MRField.Release.QACornerFibres
import MRField.Release.ScoutDigitSum

/-! Actual missing-corner cochain equations and upper multiplicative
cocycle at r=1 and n=|J|+1. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8500
namespace QACorner.Projection
open Finset
open MRField MRField.Arch MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift ECPoints.Global MRChecks.Cochains
variable {K : Type} [Field K] [NumberField K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {D : AddMonoid.End M} {E : AddMonoid.End N}
  {c p : ℕ} [Fact p.Prime]
  {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P E c)
  (h : ∀ x : level D 1, p • x = 0)
  {α : DiscreteAction (SAV.GK K) M} {β : DiscreteAction (SAV.GK K) N}
  {L : α.stable D} {H : β.stable E}
local notation "G" => SAV.GK K
local notation "χ" => MonoidHom.comp (tateLine (number K) p) (MulEquiv.toMonoidHom (group K))
local notation "σ" => spin (F := K) (L := AlgebraicClosure K)
variable {ι U U' : Type} [DecidableEq ι] {t : ℕ} {z : ι} {J : Finset ι}
    [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup U'] [Module (Coeff.O p t) U']
    {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    {F' : Facets (Coeff.pi p t) z J (SAV.GK K) U'}
    (X : Projection F L) (Y : Projection F' H)
    (S : Set (FinPlace (number K)))
local notation "π" => Coeff.pi p t
local notation "s" => residue p t
local notation "B" => Residue.add f h
local notation "n" => (#J+1)
def rep (x : X.Solution h) : G → U := by
  let := AddCommGroup.zmodModule h
  let := action (level.action 1 L)
  let := action (level.action (1+n) L)
  exact x.val

variable (x : X.Solution h) (y : Y.Solution (Residue.dual_exponent f h))
local notation "δ" => X.delta (X.rep h x)
local notation "y₁" => Y.up (Y.rep (Residue.dual_exponent f h) y)
local notation "b₂" => X.correction f h Y S
local notation "Z" => Across.archive (Digit.corrected f H δ y₁ b₂)

/-- The primitive, the secondary term and the shared defect are all
constructed from the integral input. -/
theorem equations (d : X.Source f h Y S) : Digit.Equations f h L H δ y₁ b₂ := by
  let := AddCommGroup.zmodModule h
  let := AddCommGroup.zmodModule (Residue.dual_exponent f h)
  let := action (level.action 1 L)
  let := action (level.action (1+n) L)
  let := action (level.action 1 H)
  let := action (level.action (1+n) H)
  let := Digit.units σ
  let := Digit.scale χ
  let : SMulCommClass G (ZMod p) (ZMod p) :=
    ⟨fun g a b => mul_left_comm (χ g) a b⟩
  have old := X.source_old f h Y S d J (Subset.refl J)
  have prim : X.levels.Primitive Y.levels B (X.oldPrimitive f h Y S) :=
    ⟨old.continuous,old.solves⟩
  obtain ⟨lδ,ly,lc,cy,a,eδ,eb⟩ := X.levels.corrected Y.levels B d.continuousX d.continuousY
    d.switch (scalar_lc (K := K)) (residual_pairing f h L H d.paired) d.opposite x y prim
    (inject D 1 n) (level.reduce E 1 n) X.last (fun _ => rfl) (reduce_act H 1 n)
  exact ⟨lδ,ly,lc,d.paired,cy,a,eδ,eb⟩

theorem corrected_cycle (d : X.Source f h Y S) :
    Selmer.Primitive.LC₂ (nhds) Z ∧
    MulBar.Cycle (ECPoints.Global.Procyclic.Relative.spinK (number K)) Z ∧
    ∀ g u, Z g u ^ (p^(n+1)) = 1 := by
  obtain ⟨lδ,ly,lb,e,hy,a,eδ,eb⟩ := X.equations f h Y S x y d
  exact ⟨Across.lc (Digit.lc f H δ y₁ b₂ lδ ly lb),
    Across.cycle (Digit.closed f h L H δ y₁ b₂ e hy a eδ eb),
    Across.kills (Digit.kills f H δ y₁ b₂ (n+1) (Nat.succ_pos n)
      (Digit.high h (by decide) n))⟩

end QACorner.Projection
#print axioms QACorner.Projection.equations
#print axioms QACorner.Projection.corrected_cycle
