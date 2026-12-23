import MRField.Release.QACornerMap
import MRField.Release.QACornerPrimary
import MRField.Release.ScoutLatAction

/-! The projection of a trace tower to an arbitrary working lattice.
The source of the coefficient map need only include primary torsion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace QACorner.Readings
open MRField MRScout.Lattice
variable {p t e l : ℕ} [Fact p.Prime] {U V M N G : Type}
  [AddCommGroup U] [AddCommGroup V] [Module (Coeff.O p t) U] [Module (Coeff.O p t) V]
  [AddCommGroup M] [AddCommGroup N] [Group G] [TopologicalSpace G]
  {D : AddMonoid.End M} {E : AddMonoid.End N}
  {α : DiscreteAction G M} {β : DiscreteAction G N}
  (q : Readings (Coeff.pi p t) U D) (r : Readings (Coeff.pi p t) V E)
  (ram : Ramified α D p e)
  (s : Scale (Primary.operator p D) E l)
  (complete : r.Complete) (sep : r.Separates)
local notation "π" => Coeff.pi p t
local notation "R" => Coeff.O p t
local notation "X" => AddCommGroup.primaryComponent M p
local notation "j" => AddSubgroup.subtype X

def component : Readings π U (Primary.operator p D) where
  value n := (q.value n).codRestrict X fun x =>
    AddCommGroup.mem_primaryComponent.mpr ⟨n,ram.killed (q.killed n x)⟩
  zero x := Subtype.ext (q.zero x)
  step n x := Subtype.ext (q.step n x)
  down n x := Subtype.ext (q.down n x)
  kernel n x h := q.kernel n x (congrArg Subtype.val h)
  onto n y k := by
    obtain ⟨x,h⟩ := q.onto n y.val ((Primary.killed p).mp k)
    exact ⟨x,Subtype.ext h⟩

def project : U →ₗ[R] V :=
  (q.component ram).send r s.out s.forward complete sep

theorem project_at (x : U) (n : ℕ) : r.value n (q.project r ram s complete sep x) =
    s.out ((q.component ram).value n x) :=
  (q.component ram).send_at r s.out s.forward complete sep x n

theorem project_test {A : Type} (d : LocalRule D A) {x : A → U}
    (h : x ∈ q.condition d) :
    q.project r ram s complete sep ∘ x ∈ r.condition ((d.primary ram).push s.out s.forward) :=
  (q.component ram).sends_condition r s.out s.forward complete sep (d.primary ram)
    (fun n => h n)

theorem project_action (eq : Carries s (Primary.action p α) β) {x y : U} (g : G)
    (h : ∀ n, q.value n y = α.act g (q.value n x)) :
    q.project r ram s complete sep y =
      r.motion (eq.stable (Primary.stable p ram.stable)) complete sep g
        (q.project r ram s complete sep x) := by
  apply sep
  intro n
  rw [project_at,move,project_at,← eq.out]
  exact congrArg s.out (Subtype.ext (h n))

end QACorner.Readings
#print axioms QACorner.Readings.component
#print axioms QACorner.Readings.project
#print axioms QACorner.Readings.project_at
#print axioms QACorner.Readings.project_test
#print axioms QACorner.Readings.project_action
