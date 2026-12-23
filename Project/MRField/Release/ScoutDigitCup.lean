import MRField.Release.ScoutDigitAction
import MRField.Release.ScoutEndCup

/-!
# Combining the upper cup and the residual correction

The last coefficient is calculated in the existing cyclotomic
coordinates. The result is a continuous multiplicative two-cocycle.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 5600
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

def corrected (g t : G) : U :=
  (pair f (r+n) (δ g) ((level.action (r+n) H).act g (y t))).toMul /
    (Line.root K p (b g t)).toMul

theorem closed :
    letI := units σ
    letI := scale χ
    letI := action (level.action (r+n) L)
    letI := action (level.action (r+n) H)
    letI := action (level.action r H)
    ∀ (_ : Equivariant G (pair f (r+n))) (_ : Crossed y)
      (a : G → G → level D r)
      (_ : ∀ g t, d1 δ g t = inject D r n (a g t))
      (_ : ∀ g t u, d2 b g t u =
        Residue.add f h (a g t) ((g*t) • level.reduce F r n (y u))),
      MulBar.Cycle σ (corrected f H δ y b) := by
  let := units σ
  let := scale χ
  let := action (level.action (r+n) L)
  let := action (level.action (r+n) H)
  let := action (level.action r H)
  intro e hy a hd hb
  exact cycle σ (fun g t => cup (pair f (r+n)) δ y g t - Line.root K p (b g t))
    (EndCup.corrected (pair f (r+n)) (Residue.add f h)
      (inject D r n) (level.reduce F r n) (Line.root K p)
      (reduce_act H r n) (Line.equivariant K) (Residue.top f h n) e δ y hy a b hd hb)

omit [Fact p.Prime] in
theorem lc (ld : IsLocallyConstant δ) (ly : IsLocallyConstant y)
    (lb : IsLocallyConstant (uncurry b)) :
    IsLocallyConstant (uncurry (corrected f H δ y b)) := by
  have e := locally (level.action (r+n) H) (fun x w => (pair f (r+n) x w).toMul) ld ly
  exact e.div (lb.comp (fun z => (Line.root K p z).toMul))

omit [Fact p.Prime] in
theorem kills (m : ℕ) (hm : 0 < m) (hx : ∀ x : level D (r+n), p^m • x = 0)
    (g t : G) : corrected f H δ y b g t ^ (p^m) = 1 := by
  let w := (level.action (r+n) H).act g (y t)
  have e : (pair f (r+n) (δ g) w).toMul ^ (p^m) = 1 :=
    Residue.exponent f hx _ _
  have e' : (Line.root K p (b g t)).toMul ^ (p^m) = 1 := by
    obtain ⟨t',eq⟩ := dvd_pow_self p hm.ne'
    rw [eq,pow_mul,Line.power,one_pow]
  dsimp only [w] at e
  rw [corrected,div_pow,e,e',div_one]

end MRScout.Digit
#print axioms MRScout.Digit.closed
#print axioms MRScout.Digit.lc
#print axioms MRScout.Digit.kills

