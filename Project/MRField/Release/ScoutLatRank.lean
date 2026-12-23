import MRField.Release.ScoutLatTranspose
import Mathlib.GroupTheory.Coset.Card

/-!
# Compare the sizes of the two images

Restriction sets up a character map from the second image to the dual
of the first. Its kernel fits inside a single fixed parameter level.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
namespace Projector
variable (u v : Projector D l) (P : Family D Z)
local notation "X" => level u.operator r
local notation "Y" => level v.operator r

def cross (r : ℕ) : level v.operator r →+ level u.operator r →+ Z :=
  AddMonoidHom.mk' (fun y : level v.operator r => AddMonoidHom.mk'
    (fun x : level u.operator r => P.b r (u.scale.back x.val) (v.scale.back y.val)) (by
      intro x z
      change P.b r (u.scale.back (x.val+z.val)) _ = _
      rw [map_add]
      exact P.left r _ _ _ (u.scale.upper x.property) (u.scale.upper z.property)
        (v.scale.upper y.property))) (by
    intro y z
    apply AddMonoidHom.ext
    intro x
    change P.b r (u.scale.back x.val) (v.scale.back (y.val+z.val)) =
      P.b r (u.scale.back x.val) (v.scale.back y.val) + P.b r (u.scale.back x.val) (v.scale.back z.val)
    rw [map_add]
    exact P.right r _ _ _ (u.scale.upper x.property) (v.scale.upper y.property)
      (v.scale.upper z.property))

theorem trapped (adj : u.Adjoint v P) (bd : Bounded P c) (y : Y)
    (hy : y ∈ (u.cross v P r).ker) : (v.operator^(c+l)) y.val = 0 := by
  have ky := v.scale.upper (r := r) y.property
  have test : (D^l) (v.scale.back y.val) ∈ rad P r := by
    refine ⟨iterate D l ky,fun x hx => ?_⟩
    have e : v.e (v.scale.back y.val) = (D^l) (v.scale.back y.val) :=
      (congrArg v.scale.back (v.scale.turn y.val)).trans (v.scale.back_pow l y.val)
    rw [← e,← adj _ _ _ hx ky]
    exact DFunLike.congr_fun (show u.cross v P r y = 0 from hy)
      (⟨u.scale.out x,u.scale.lower hx⟩ : X)
  have h : (D^c) ((D^l) (v.scale.back y.val)) = 0 := bd r test
  have e := v.scale.back_pow (c+l) y.val
  rw [pow_add D,end_mul,h] at e
  exact Subtype.ext e

theorem card_kernel (adj : u.Adjoint v P) (bd : Bounded P c)
    (fin : ∀ r, Finite (level D r)) (r : ℕ) :
    Nat.card (u.cross v P r).ker ≤ Nat.card (level v.operator (c+l)) := by
  let f : (u.cross v P r).ker → level v.operator (c+l) :=
    fun y => ⟨y.val.val,u.trapped v P adj bd y.val y.property⟩
  have : Finite (level v.operator (c+l)) := v.scale.finite P.onto (fin _)
  exact Nat.card_le_card_of_injective f
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun i : level v.operator (c+l) => i.val) e)))

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {B : Family D (Additive Kˣ)}

theorem growth (adj : u.Adjoint v B) (bd : Bounded B c)
    (fin : ∀ r, Finite (level D r)) (r : ℕ) :
    Nat.card v.operator.ker ^ r ≤ Nat.card u.operator.ker ^ r *
      Nat.card v.operator.ker ^ (c+l) := by
  have : Finite (level u.operator r) := u.scale.finite B.onto (fin _)
  let f := u.cross v B r
  obtain ⟨χ⟩ := Perfect.characterEquiv (level u.operator r) K
  have hr : Nat.card f.range ≤ Nat.card (level u.operator r) :=
    Nat.card_le_card_of_injective (fun x : f.range => χ x.val)
      (fun _ _ e => Subtype.ext (χ.injective e))
  rw [← level.size _ _ (v.scale.onto_param B.onto),← level.size _ _ (u.scale.onto_param B.onto),
    ← level.size _ _ (v.scale.onto_param B.onto),
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
  exact Nat.mul_le_mul hr (u.card_kernel v B adj bd fin r)

end Projector
end MRScout.Lattice
#print axioms MRScout.Lattice.Projector.cross
#print axioms MRScout.Lattice.Projector.trapped
#print axioms MRScout.Lattice.Projector.growth
