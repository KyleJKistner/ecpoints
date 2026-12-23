import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Log

/-!
# Change of domain and codomain with exact size

Precompose with a surjection. Functions in the old space can take
values in a larger group provided they land in the chosen subgroup.
The same proof handles global and local restrictions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace MRScout.Residual.Transport
open Function Module
open scoped Classical

variable (p : ℕ) [Fact p.Prime] {M I J : Type} [AddCommGroup M]
    (H : AddSubgroup M) [Module (ZMod p) H] (u : J → I)
    (E : AddSubgroup (I → M))
local notation "k" => ZMod p

def view : Submodule k (J → H) := AddSubgroup.toZModSubmodule p
  { carrier := {f | ∃ z ∈ E, ∀ g, (f g).val = z (u g)}
    zero_mem' := ⟨0,E.zero_mem,fun _ => rfl⟩
    add_mem' := by
      rintro f g ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
      exact ⟨x+y,E.add_mem hx hy,fun t => congrArg₂ (·+·) (ex t) (ey t)⟩
    neg_mem' := by
      rintro f ⟨x,hx,ex⟩
      exact ⟨-x,E.neg_mem hx, fun t => congrArg Neg.neg (ex t)⟩ }

variable (onto : Surjective u) (values : ∀ z ∈ E, ∀ i, z i ∈ H)

include onto values in
def same : E ≃ view p H u E :=
  let f : E → view p H u E := fun z =>
    ⟨fun g => ⟨z.val (u g),values _ z.property _⟩, z.val,z.property,fun _ => rfl⟩
  Equiv.ofBijective f (by
    constructor
    · intro z w he
      apply Subtype.ext
      funext i
      obtain ⟨g,rfl⟩ := onto i
      exact congrArg (fun v : view p H u E => (v.val g).val) he
    · rintro ⟨f,z,hz,eq⟩
      exact ⟨⟨z,hz⟩, Subtype.ext (funext fun t => Subtype.ext (eq t).symm)⟩)

include onto values in
theorem finite_view [Finite E] : Finite (view p H u E) :=
  Finite.of_equiv E (same p H u E onto values)

theorem std_card (p : ℕ) [hp : Fact p.Prime] (V : Type) [AddCommGroup V]
    [Module (ZMod p) V] [Finite V] :
    Nat.card V = p ^ finrank (ZMod p) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card (α := ZMod p),
    ZMod.card]

include onto values in
theorem view_card [Finite E] :
    Nat.card E = p ^ finrank k (view p H u E) := by
  have := finite_view p H u E onto values
  exact (Nat.card_congr (same p H u E onto values)).trans (std_card p _)

end MRScout.Residual.Transport
#print axioms MRScout.Residual.Transport.view
#print axioms MRScout.Residual.Transport.same
#print axioms MRScout.Residual.Transport.finite_view
#print axioms MRScout.Residual.Transport.std_card
#print axioms MRScout.Residual.Transport.view_card
