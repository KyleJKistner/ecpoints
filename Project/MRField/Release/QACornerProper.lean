import MRField.Release.QACornerVertex
import MRField.Release.QACornerDivide

/-!
# Input from a punctured panel

Record the action at every character, and a finite point only at each
proper vertex. The point may depend on the precision. The shifted
division tower of Readings.shifted supplies precisely this field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3350000
set_option maxRecDepth 8400
namespace QACorner
open MRField MRField.Orbit MRChecks.Interpolation MRChecks.Action MRChecks.Power Finset
variable {K : Type} [Field K] (A : SAV.AbVar K)
    {p t : ℕ} [Fact p.Prime]
    {ι U : Type} [DecidableEq ι] [AddCommGroup U] [Module (Coeff.O p t) U]
    {z : ι} {J : Finset ι}
    (F : Facets (Coeff.pi p t) z J (SAV.GK K) U)
    (q : Readings (Coeff.pi p t) U (Change.D A p t K))
local notation "π" => Coeff.pi p t
local notation "D" => insert z J
local notation "G" => SAV.GK K

structure PanelData where
  char : Finset ι → SAV.GK K →* Indices p t
  lc : ∀ I, IsLocallyConstant (char I)
  action : ∀ I, I ⊆ insert z J → ∀ g n x, q.value n
    (factor (Coeff.pi p t) (F.a g) I (z::J.toList) • F.base g x) =
      (Change.model A (char I) (lc I)).act g (q.value n x)
  proper : ∀ I ⊂ insert z J, q.FromPoint (Change.model A (char I) (lc I))
    (fun g => eval (Coeff.pi p t) (F.raw g) I)

namespace PanelData
variable {A F q} (P : PanelData A F q)

theorem empty (g : G) (n : ℕ) (x : U) :
    q.value n (F.base g x) = (Change.model A (P.char ∅) (P.lc ∅)).act g (q.value n x) := by
  have one (a : List ι) : factor π (F.a g) ∅ a = 1 := by
    induction a with
    | nil => rfl
    | cons i a ih => simp [MRChecks.Action.factor,ih]
  simpa only [one,one_smul] using P.action ∅ (empty_subset _) g n x

theorem full : q.Compatible F (Change.model A (P.char D) (P.lc D)) :=
  fun g n x => (P.action D (Subset.refl _) g n x).symm

include P in
theorem continuous : F.continuous :=
  fun _ hi => q.point_continuous _ (P.proper _ hi)

include P in
theorem exact_at (sep : q.Separates) (g k : G) {I : Finset ι} (hi : I ⊂ D) :
    factor π (F.a g) I (z::J.toList) • F.base g (eval π (F.raw k) I) -
      eval π (F.raw (g*k)) I + eval π (F.raw g) I = 0 :=
  q.point_exact _ sep (P.proper I hi)
    (fun a u => factor π (F.a a) I (z::J.toList) • F.base a u)
    (fun n a x => P.action I hi.1 a n x) g k

variable [NumberField K] (i : Point) {φ : SAV.GK K →* Indices p t} (hc : IsLocallyConstant φ)

theorem local_test {I : Finset ι} (hi : I ⊂ D)
    (same : ∀ g, P.char I (Point.map K i g) = φ (Point.map K i g)) :
    (fun g : G => eval π (F.raw g) I) ∘ Point.map K i ∈ q.condition (Kummer.rule A φ hc i) :=
  Readings.point_test A (P.char I) φ (P.lc I) hc i q
    (x := fun g => eval π (F.raw g) I) (P.proper I hi) same

end PanelData
end QACorner
#print axioms QACorner.PanelData.empty
#print axioms QACorner.PanelData.full
#print axioms QACorner.PanelData.continuous
#print axioms QACorner.PanelData.exact_at
#print axioms QACorner.PanelData.local_test
