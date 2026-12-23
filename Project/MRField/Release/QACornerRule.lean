import MRField.Release.QACornerAllowed
import MRField.Release.QACornerWindow

/-! Build a window for a family of compatible local rules. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7200
namespace QACorner.Readings
open Finset MRField MRField.LiftGap
variable {K : Type} [Field K] [NumberField K] {ι U M : Type} [DecidableEq ι]
    {p t : ℕ} [Fact p.Prime] [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup M] {D : AddMonoid.End M} {ρ : DiscreteAction (SAV.GK K) M}
    {z : ι} {J : Finset ι} {F : Facets (Coeff.pi p t) z J (SAV.GK K) U}
    (q : Readings (Coeff.pi p t) U D) (L : ρ.stable D)
    (e : q.Compatible F ρ) (a b : Point)
    (d : ∀ i, LocalRule D (Point.group K i))
local notation "height" => (1+(#J+1))
def window (complete : q.Complete)
    {W : Type} [AddCommGroup W] (op : AddMonoid.End W) [Finite op.ker]
    {l r N : ℕ} (c : Compare op (LocalRule.parameter ρ
      (fun i : ↥(Point.places K a b) => (Point.map K i.val : Point.group K i.val → SAV.GK K))
      (fun i => d i.val) L) l)
    (gap : MRChecks.Windows.free (lengths op) r N)
    (enough : l+height ≤ N) (room : r+l+2 ≤ #J) :
    (q.projection L e).Window a b (fun i => q.condition (d i)) where
  readings := q
  action := e
  same := rfl
  space := LocalRule.space ρ
      (fun i : ↥(Point.places K a b) => (Point.map K i.val : Point.group K i.val → SAV.GK K))
      (fun i => d i.val) q L complete (#J) height
  W := W
  parameter := op
  cost := l
  lower := r
  upper := N
  comparison := c
  gap := gap
  enough := enough
  room := room

end QACorner.Readings
#print axioms QACorner.Readings.window
