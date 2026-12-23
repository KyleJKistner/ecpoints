import MRField.Release.QACornerConditions

/-!
# Recovering the integral action from individual readings

Separation and completeness suffice, even when the lattice is presented
by a change of coordinates. The graph is stable under the parameter,
so it is stable under the full coefficient ring.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace QACorner
open MRField
variable {p t : ℕ} [Fact p.Prime] {U M : Type} [AddCommGroup U] [AddCommGroup M]
    [Module (Coeff.O p t) U] {D : AddMonoid.End M}

def linearize (u : U →+ U) (h : ∀ x, u (Coeff.pi p t • x) = Coeff.pi p t • u x) :
    Module.End (Coeff.O p t) U where
  __ := u
  map_smul' := by
    let H : AddSubgroup (U × U) := {
      carrier := {x | u x.1 = x.2}
      zero_mem' := map_zero _
      add_mem' := fun {x y} hx hy => (map_add u x.1 y.1).trans (congrArg₂ (· + ·) hx hy)
      neg_mem' := fun {x} hx => (map_neg u x.1).trans (congrArg Neg.neg hx) }
    have stable (x) (hx : x ∈ H) : Coeff.pi p t • x ∈ H :=
      (h x.1).trans (congrArg ((Coeff.pi p t) • ·) hx)
    intro c x
    exact scalar_mem H stable c (show (x,u x) ∈ H from rfl)

namespace Readings
variable (q : Readings (Coeff.pi p t) U D) {G : Type} [Group G] [TopologicalSpace G]
    {ρ : DiscreteAction G M} (L : ρ.stable D) (complete : q.Complete)

def Separates : Prop := ∀ x y : U, (∀ n, q.value n x = q.value n y) → x = y

variable (sep : q.Separates)

include L complete in
theorem act_exists (g : G) (x : U) : ∃ y, ∀ n, q.value n y = ρ.act g (q.value n x) := by
  apply complete
  · rw [q.zero,map_zero]
  intro n
  exact (DFunLike.congr_fun (L g).symm.eq (q.value (n+1) x)).trans
    (congrArg (ρ.act g) (q.down n x))

def additive (g : G) : U →+ U where
  toFun x := (q.act_exists L complete g x).choose
  map_zero' := sep _ _ (fun n => by
    rw [(q.act_exists L complete g 0).choose_spec,map_zero,map_zero])
  map_add' x y := sep _ _ (fun n => by
    rw [(q.act_exists L complete g (x+y)).choose_spec,map_add,map_add,map_add,
      (q.act_exists L complete g x).choose_spec,(q.act_exists L complete g y).choose_spec])

theorem additive_at (g : G) (x : U) (n : ℕ) :
    q.value n (q.additive L complete sep g x) = ρ.act g (q.value n x) :=
  (q.act_exists L complete g x).choose_spec n

def motion (g : G) : Module.End (Coeff.O p t) U :=
  linearize (q.additive L complete sep g) (by
    intro x
    apply sep
    intro n
    rw [q.additive_at,q.step,q.step,q.additive_at]
    exact DFunLike.congr_fun (L g).eq _)

theorem move (g : G) (x : U) (n : ℕ) :
    q.value n (q.motion L complete sep g x) = ρ.act g (q.value n x) :=
  q.additive_at L complete sep g x n

theorem first_split (g : G) (h : ∀ x, (level.action 1 L).act g x = x) (x : U) :
    ∃ w, q.motion L complete sep g x - x = Coeff.pi p t • w := by
  have z : q.value 1 (q.motion L complete sep g x - x) = 0 := by
    rw [map_sub,q.move,sub_eq_zero]
    exact congrArg Subtype.val (h (q.cut 1 x))
  obtain ⟨w,hw⟩ := q.kernel _ _ z
  exact ⟨w,by simpa only [pow_one] using hw⟩

end Readings
end QACorner
#print axioms QACorner.linearize
#print axioms QACorner.Readings.motion
#print axioms QACorner.Readings.move
#print axioms QACorner.Readings.first_split
