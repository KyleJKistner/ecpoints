import MRField.Release.QACornerComponent

/-!
# Clearing the index on integral towers

The return map constructs an actual preimage after multiplying by
the cost of the scale. Thus an equivariance identity on the projected
tower extends to the whole working lattice by cancellation.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2150000
namespace QACorner.Readings
open MRField MRScout.Lattice MRChecks.Action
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
local notation "j" => AddSubgroup.subtype (AddCommGroup.primaryComponent M p)
local notation "u" => project q r ram s complete sep

theorem clears (full : q.Complete) (y : V) : ∃ x, u x = π^l • y := by
  let f := fun n => j (s.back (r.value n y))
  have zero : f 0 = 0 := by unfold f; rw [r.zero,map_zero,map_zero]
  have step (n : ℕ) : D (f (n+1)) = f n :=
    (congrArg j (s.reverse (r.value (n+1) y))).symm.trans
      (congrArg (fun z => j (s.back z)) (r.down n y))
  obtain ⟨x,hx⟩ := full f zero step
  refine ⟨x,sep _ _ fun n => ?_⟩
  have h : (q.component ram).value n x = s.back (r.value n y) := Subtype.ext (hx n)
  rw [project_at,h,s.turn,r.scale]

theorem extend_identity (full : q.Complete) (a b : Module.End R V)
    (h : ∀ x, a (u x) = b (u x)) (y : V) : a y = b y := by
  obtain ⟨x,hx⟩ := q.clears r ram s complete sep full y
  exact r.regularity sep l (by
    change π^l • a y = π^l • b y
    rw [← map_smul,← map_smul,← hx,h])

theorem transfer_action (full : q.Complete) (eq : Carries s (Primary.action p α) β)
    (a : G → Module.End R U) (b : G → Module.End R V)
    (equiv : ∀ g x, u (a g x) = b g (u x))
    (read : ∀ g n x, q.value n (a g x) = α.act g (q.value n x)) :
    ∀ g n y, r.value n (b g y) = β.act g (r.value n y) := by
  intro g n y
  let L := eq.stable (Primary.stable p ram.stable)
  have same (x : U) : b g (u x) = r.motion L complete sep g (u x) :=
    (equiv g x).symm.trans (q.project_action r ram s complete sep eq g (fun k => read g k x))
  rw [q.extend_identity r ram s complete sep full _ _ same y,r.move]

end QACorner.Readings
#print axioms QACorner.Readings.clears
#print axioms QACorner.Readings.extend_identity
#print axioms QACorner.Readings.transfer_action
