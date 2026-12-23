import MRField.Release.QACornerIntegral
import MRField.Release.QACornerPush

/-!
# Maps of complete towers

An additive map commuting with the parameter induces a linear map to
the complete separated target. A separated tower already has the
regularity required for dividing projected coefficients.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1950000
namespace QACorner.Readings
open MRField MRChecks.Power
variable {p t : ℕ} [Fact p.Prime] {U V M N : Type}
  [AddCommGroup U] [AddCommGroup V] [Module (Coeff.O p t) U] [Module (Coeff.O p t) V]
  [AddCommGroup M] [AddCommGroup N] {D : AddMonoid.End M} {E : AddMonoid.End N}
  (q : Readings (Coeff.pi p t) U D) (r : Readings (Coeff.pi p t) V E)
  (f : M →+ N) (comm : ∀ x, f (D x) = E (f x))
  (complete : r.Complete) (sep : r.Separates)
local notation "π" => Coeff.pi p t
local notation "R" => Coeff.O p t

include sep in
theorem regularity : regular π V := by
  intro n x y h
  apply sep
  intro b
  have eq (z : V) : r.value (b+n) (π^n • z) = r.value b z :=
    (r.scale _ _ z).trans (r.lower _ _ z)
  exact (eq x).symm.trans ((congrArg (r.value (b+n)) h).trans (eq y))

include comm complete in
theorem send_exists (x : U) : ∃ y, ∀ n, r.value n y = f (q.value n x) := by
  apply complete
  · rw [q.zero,map_zero]
  intro n
  rw [← comm,q.down]

def sendAdd : U →+ V where
  toFun x := (q.send_exists r f comm complete x).choose
  map_zero' := sep _ _ fun n => by
    rw [(q.send_exists r f comm complete 0).choose_spec,map_zero,map_zero,map_zero]
  map_add' x y := sep _ _ fun n => by
    rw [(q.send_exists r f comm complete (x+y)).choose_spec,map_add,map_add,map_add,
      (q.send_exists r f comm complete x).choose_spec,(q.send_exists r f comm complete y).choose_spec]

theorem sendAdd_at (x : U) (n : ℕ) : r.value n (q.sendAdd r f comm complete sep x) =
    f (q.value n x) := (q.send_exists r f comm complete x).choose_spec n

def send : U →ₗ[R] V where
  __ := q.sendAdd r f comm complete sep
  map_smul' := by
    let a := q.sendAdd r f comm complete sep
    let H : AddSubgroup (U × V) := {
      carrier := {z | a z.1 = z.2}
      zero_mem' := map_zero _
      add_mem' := fun {x y} hx hy => (map_add a x.1 y.1).trans (congrArg₂ (· + ·) hx hy)
      neg_mem' := fun {x} hx => (map_neg a x.1).trans (congrArg Neg.neg hx) }
    have stable (z) (hz : z ∈ H) : π • z ∈ H := by
      change a z.1 = z.2 at hz
      change a (π • z.1) = π • z.2
      rw [← hz]
      apply sep
      intro n
      dsimp only [a]
      rw [sendAdd_at,r.step,sendAdd_at,q.step,comm]
    intro c x
    exact scalar_mem H stable c (show (x,a x) ∈ H from rfl)

theorem send_at (x : U) (n : ℕ) : r.value n (q.send r f comm complete sep x) =
    f (q.value n x) := q.sendAdd_at r f comm complete sep x n

theorem sends_condition {A : Type} (d : LocalRule D A) {x : A → U} (h : x ∈ q.condition d) :
    (q.send r f comm complete sep) ∘ x ∈ r.condition (d.push f comm) := by
  intro n
  exact (d.push_mem f comm).mpr
    ⟨n,q.value n ∘ x,h n,fun g => q.killed n (x g),fun g => (q.send_at r f comm complete sep (x g) n).symm⟩

end QACorner.Readings
#print axioms QACorner.Readings.regularity
#print axioms QACorner.Readings.send
#print axioms QACorner.Readings.send_at
#print axioms QACorner.Readings.sends_condition
