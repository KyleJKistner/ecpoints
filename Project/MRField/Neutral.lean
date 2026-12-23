import MRField.MoveBlock
import MRField.ConditionBound
import MRField.MarkChange

/-! # A single coefficient action before choosing a twist -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l) {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}

abbrev neutral : Kernel (model A (1 : GK k →* Indices p a) (one_lc _ _ _)) (D A p a k) l :=
  specialize N 1 (one_lc _ _ _)

abbrev Block := (neutral N).Subspace

def full : Block N where
  H := N.parameter.ker
  killed := le_rfl
  stable g := by
    intro x hx
    change (neutral N).parameter ((neutral N).action.act g x) = 0
    rw [← end_mul,← ((neutral N).equivariant
      (ramified p a (pointAction A k) _ _).stable g).eq,end_mul,
        show (neutral N).parameter x = 0 from hx,map_zero]

omit [NumberField k] in
theorem same_residual (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    {x : N.Space} (hx : N.parameter x = 0) (g : GK k) :
    (specialize N φ hc).action.act g x = (neutral N).action.act g x :=
  specialize_same N 1 φ (one_lc _ _ _) hc hx g

def useBlock (H : Block N) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ) :
    (specialize N φ hc).Subspace :=
  moveBlock N 1 φ (one_lc _ _ _) hc H

theorem neutral_unramified : unramified (neutral N).action N.parameter.ker (Good A p) := by
  intro v hv t ht x hx
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  have hy := (neutral N).torsion_lift (n := 1) (y := y)
    (by rw [pow_one]; exact (neutral N).killed_first hx)
  have h : (model A (1 : GK k →* Indices p a) (one_lc _ _ _)).act t y = y := by
    apply Subtype.ext
    funext j
    unfold model
    rw [twist_apply,MonoidHom.one_apply,inv_one,one_mul]
    exact InertiaGood.torsion (on_inertia v.2 hv) ht _ (n := l+1)
      (congrFun (congrArg Subtype.val hy) _)
  exact congrArg N.q h

theorem block_finite (H : Block N) : Finite H.H := by
  have := finite_delta A p a
  exact (neutral N).finite_space H (delta_surj p a A)

theorem first_finite : Finite N.parameter.ker := block_finite N (full N)

instance finite_blocks : Finite (Block N) := by
  have := first_finite N
  let f : Block N → Set N.parameter.ker := fun H => {x | x.val ∈ H.H}
  apply Finite.of_injective f
  intro H U e
  have eq : H.H = U.H := by
    ext x
    exact ⟨fun h => (Set.ext_iff.mp e ⟨x,H.killed h⟩).mp h,
      fun h => (Set.ext_iff.mp e ⟨x,U.killed h⟩).mpr h⟩
  cases H
  cases U
  cases eq
  rfl

end MRField.Ambient
#print axioms MRField.Ambient.neutral_unramified
#print axioms MRField.Ambient.finite_blocks
