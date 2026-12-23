import MRField.Release.QACornerDigits
import MRField.Release.ScoutDigitForm

/-! First-level equivariance from the upper pairing alone. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5800
namespace QACorner
open MRField MRField.Arch MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift ECPoints.Global MRChecks.Cochains
variable {K : Type} [Field K] [NumberField K]
  {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {D : AddMonoid.End M} {E : AddMonoid.End N}
  {c p : ℕ} [Fact p.Prime]
  {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P E c)
  (h : ∀ x : level D 1, p • x = 0)
  {α : DiscreteAction (SAV.GK K) M} {β : DiscreteAction (SAV.GK K) N}
  (L : α.stable D) (H : β.stable E)
local notation "G" => SAV.GK K
local notation "χ" => MonoidHom.comp (tateLine (number K) p) (MulEquiv.toMonoidHom (group K))
local notation "σ" => spin (F := K) (L := AlgebraicClosure K)

def Paired (r : ℕ) : Prop :=
  ∀ g : G, ∀ x y, Additive.ofMul (σ g (pair f r x y).toMul) =
    pair f r ((level.action r L).act g x) ((level.action r H).act g y)

omit [NumberField K] in
theorem lower_pairing {r n : ℕ} (e : Paired f L H (r+n)) : Paired f L H r := by
  intro g x y
  obtain ⟨w,rfl⟩ := level.reduce_surj E r n (Reduction.surj f) y
  have a : (level.action (r+n) L).act g (inject D r n x) =
      inject D r n ((level.action r L).act g x) := Subtype.ext rfl
  have b : level.reduce E r n ((level.action (r+n) H).act g w) =
      (level.action r H).act g (level.reduce E r n w) := reduce_act H r n g w
  rw [← Scalar.top,e g,a,Scalar.top,b]

theorem residual_pairing {n : ℕ} (e : Paired f L H (1+n)) (g : G) (x y) :
    χ g * Residue.add f h x y =
      Residue.add f h ((level.action 1 L).act g x) ((level.action 1 H).act g y) := by
  apply Line.unique K p
  change Line.root K p (tateLine (number K) p (group K g) * Residue.value f h x y) =
    Line.root K p (Residue.value f h _ _)
  rw [Line.equivariant, Residue.value_spec, Residue.value_spec,lower_pairing f L H e g]

end QACorner
#print axioms QACorner.lower_pairing
#print axioms QACorner.residual_pairing
