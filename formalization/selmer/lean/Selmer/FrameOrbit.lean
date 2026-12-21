import Selmer.FrameTupleSign

/-!
# The permutation action on a transitive orbit

A point stabilizer equal to the kernel of the character determines an
indexing of the orbit once a base point is chosen. In these coordinates
the action on functions uses pullback by the inverse permutation. This
gives the negative sign in the tuple construction, also for the total
character at a specialization.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open KummerPreimage KummerPreimage.Tower Primitive Additive Matrix Normalize

variable {p : ℕ} [NeZero p] {Γ X : Type*} [Group Γ] [MulAction Γ X]
  (χ : Additive Γ →+ Fin p) (x₀ : X) (trans : ∀ x : X, ∃ g : Γ, g • x₀ = x)
  (stab : ∀ g : Γ, g • x₀ = x₀ ↔ χ (ofMul g) = 0)
  (surj : Function.Surjective χ)

include stab in
theorem orbit_fibre (g h : Γ) :
    g • x₀ = h • x₀ ↔ χ (ofMul g) = χ (ofMul h) := by
  have act : (h⁻¹ * g) • x₀ = x₀ ↔ g • x₀ = h • x₀ := by
    rw [MulAction.mul_smul]
    constructor
    · intro e
      rw [← smul_inv_smul h (g • x₀),e]
    · intro e
      rw [e,inv_smul_smul]
  rw [← act,stab]
  change χ (-ofMul h + ofMul g) = 0 ↔ _
  rw [map_add,map_neg,neg_add_eq_zero,eq_comm]

def orbitIndex : X ≃ Fin p :=
  Equiv.ofBijective (fun x => χ (ofMul (trans x).choose)) (by
    constructor
    · intro x y e
      exact (trans x).choose_spec.symm.trans
        (((orbit_fibre χ x₀ stab _ _).mpr e).trans (trans y).choose_spec)
    · intro i
      obtain ⟨a,rfl⟩ := surj i
      exact ⟨a.toMul • x₀,(orbit_fibre χ x₀ stab _ a.toMul).mp (trans _).choose_spec⟩)

theorem orbitIndex_of_smul (g : Γ) :
    orbitIndex χ x₀ trans stab surj (g • x₀) = χ (ofMul g) :=
  (orbit_fibre χ x₀ stab _ g).mp (trans _).choose_spec

theorem orbitIndex_base :
    orbitIndex χ x₀ trans stab surj x₀ = 0 := by
  have h := orbitIndex_of_smul χ x₀ trans stab surj 1
  rw [one_smul] at h
  exact h.trans (map_zero χ)

theorem orbitIndex_action (g : Γ) (x : X) :
    orbitIndex χ x₀ trans stab surj (g • x) =
      orbitIndex χ x₀ trans stab surj x + χ (ofMul g) := by
  obtain ⟨t,rfl⟩ := trans x
  rw [← MulAction.mul_smul,orbitIndex_of_smul,orbitIndex_of_smul,add_comm]
  exact map_add χ _ _

theorem orbitIndex_inverse (g : Γ) (x : X) :
    orbitIndex χ x₀ trans stab surj (g⁻¹ • x) =
      orbitIndex χ x₀ trans stab surj x - χ (ofMul g) := by
  rw [orbitIndex_action,sub_eq_add_neg]
  exact congrArg (_ + ·) (map_neg χ (ofMul g))

def orbitZero (X E : Type*) [Fintype X] [AddCommGroup E] : AddSubgroup (X → E) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ i, (x i + y i) = 0
    rw [Finset.sum_add_distrib,show ∑ i, x i = 0 from hx,show ∑ i, y i = 0 from hy,zero_add]
  neg_mem' {x} hx := by
    change ∑ i, -(x i) = 0
    rw [Finset.sum_neg_distrib,show ∑ i, x i = 0 from hx,neg_zero]

abbrev OrbitTuples (X E : Type*) [Fintype X] [AddCommGroup E] := ↥(orbitZero X E)

def orbitTuples (E : Type*) [AddCommGroup E] [Fintype X] (q : X ≃ Fin p) :
    OrbitTuples X E ≃+ Tuples p E where
  toFun y := ⟨fun i => y.val (q.symm i),(Equiv.sum_comp q.symm y.val).trans y.property⟩
  invFun z := ⟨fun x => z.val (q x),(Equiv.sum_comp q z.val).trans z.property⟩
  left_inv y := Subtype.ext (funext fun x => congrArg y.val (q.symm_apply_apply x))
  right_inv z := Subtype.ext (funext fun i => congrArg z.val (q.apply_symm_apply i))
  map_add' _ _ := rfl

def orbitAction (X : Type*) {E : Type*} [Fintype X] [AddCommGroup E]
    [MulAction Γ X] (H : Γ →* AddMonoid.End E) : Γ →* AddMonoid.End (OrbitTuples X E) where
  toFun g := {
    toFun y := ⟨fun x => H g (y.val (g⁻¹ • x)),by
      let σ : X ≃ X := ⟨fun x => g⁻¹ • x,fun x => g • x,
        smul_inv_smul g,inv_smul_smul g⟩
      change ∑ x, H g (y.val (σ x)) = 0
      rw [← map_sum,Equiv.sum_comp σ,show ∑ i, y.val i = 0 from y.property,map_zero]⟩
    map_zero' := Subtype.ext (funext fun _ => map_zero (H g))
    map_add' y z := Subtype.ext (funext fun x => map_add (H g) (y.val (g⁻¹ • x)) (z.val (g⁻¹ • x))) }
  map_one' := by
    apply AddMonoidHom.ext
    intro y
    apply Subtype.ext
    funext x
    change H 1 (y.val ((1 : Γ)⁻¹ • x)) = y.val x
    rw [inv_one,one_smul,map_one]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro y
    apply Subtype.ext
    funext x
    change H (g*h) (y.val ((g*h)⁻¹ • x)) = H g (H h (y.val (h⁻¹ • g⁻¹ • x)))
    rw [mul_inv_rev,MulAction.mul_smul,map_mul]
    rfl


variable {J k E A : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {C : Cyclo.Data J k p} [AddCommGroup E]
  {R : Type*} [CommRing R] {ρ : R →+* k}
  {H : Γ →* AddMonoid.End E} {N : Γ → Filter Γ} (D : TateData p ρ H N)
  (comp : Complete C.π) [AddCommGroup A] [Module C.order A] (U : Augment C E A)
  [Fintype X]

namespace Augment

/-- Read the coordinates as a function on the original orbit. -/
def decode (q : X ≃ Fin p) : A ≃+ OrbitTuples X E :=
  let r : A →+ OrbitTuples X E := {
    toFun y := ⟨fun x => U.coord y (q x), (Equiv.sum_comp q (U.coord y)).trans (U.sum_zero y)⟩
    map_zero' := by
      apply Subtype.ext
      funext x
      change U.coord 0 (q x) = 0
      rw [map_zero]
      rfl
    map_add' y z := by
      apply Subtype.ext
      funext x
      change U.coord (y+z) (q x) = U.coord y (q x) + U.coord z (q x)
      rw [map_add]
      rfl }
  AddEquiv.ofBijective r (by
    constructor
    · intro y z e
      apply U.inj
      funext i
      obtain ⟨x,rfl⟩ := q.surjective i
      exact congrFun (congrArg Subtype.val e) x
    · intro v
      obtain ⟨y,hy⟩ := U.onto (fun i => v.val (q.symm i))
        ((Equiv.sum_comp q.symm v.val).trans v.property)
      refine ⟨y,Subtype.ext ?_⟩
      funext x
      change U.coord y (q x) = v.val x
      exact (congrFun hy (q x)).trans (congrArg v.val (q.symm_apply_apply x)))

theorem decode_twist (g : Γ) (y : A) :
    let q := orbitIndex χ x₀ trans stab surj
    U.decode q (pointTwist (U.plain D comp) χ g y) =
      orbitAction X H g (U.decode q y) := by
  apply Subtype.ext
  funext x
  change U.coord _ (orbitIndex χ x₀ trans stab surj x) =
    H g (U.coord y (orbitIndex χ x₀ trans stab surj (g⁻¹ • x)))
  rw [orbitIndex_inverse,U.coordinate]

end Augment

theorem orbit_sign (g : Γ) (y : OrbitTuples X E) :
    letI := tupleModule C D.prime E
    let q := orbitIndex χ x₀ trans stab surj
    orbitTuples E q (orbitAction X H g y) =
      pointTwist ((tupleModel C D.prime E).plain D comp) χ g (orbitTuples E q y) := by
  letI := tupleModule C D.prime E
  let W := tupleModel C D.prime E
  let q := orbitIndex χ x₀ trans stab surj
  have inv (v : Tuples p E) : W.decode q v = (orbitTuples E q).symm v := rfl
  apply (orbitTuples E q).symm.injective
  rw [AddEquiv.symm_apply_apply,← inv,W.decode_twist,inv,AddEquiv.symm_apply_apply]

variable (lc : LC₁ N (fun g => χ (ofMul g)))
  {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι → Additive Γ →+ Fin p) (t : ι → Fin p)

/-- A specialization uses the orbit of its total character, which is
required to be surjective in this statement. -/
theorem Augment.orbit_total
    (stable : ∀ g : Γ, g • x₀ = x₀ ↔ total χ ψ t (ofMul g) = 0)
    (onto : Function.Surjective (total χ ψ t))
    (a : Γ →* Matrix Two Two J) (e : (Two → J) ≃ₗ[J] (U.plain D comp).T)
    (act : ∀ g x, e (a g *ᵥ x) = (pointData (U.plain D comp) χ lc).action g (e x))
    (m : ℕ) (g : Γ)
    (x : primaryGroup ((pointData (U.plain D comp) χ lc).frameAt_compatible e a act)) :
    let c := (pointData (U.plain D comp) χ lc).frameAt_compatible e a act
    let q := orbitIndex (total χ ψ t) x₀ trans stable onto
    U.decode q ((geometricLayers c (atLevel C a (ν ψ) m)
      (atResidue C a)).twisted (character C.root t) g x).val =
    orbitAction X H g (U.decode q x.val) := by
  apply Subtype.ext
  funext w
  change U.coord _ (orbitIndex (total χ ψ t) x₀ trans stable onto w) =
    H g (U.coord x.val (orbitIndex (total χ ψ t) x₀ trans stable onto (g⁻¹ • w)))
  rw [orbitIndex_inverse,U.coordinate_total]

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.orbitIndex_action
#print axioms Selmer.SwitchRing.Frame.Arithmetic.orbitIndex_base
#print axioms Selmer.SwitchRing.Frame.Arithmetic.orbitTuples
#print axioms Selmer.SwitchRing.Frame.Arithmetic.orbitAction
#print axioms Selmer.SwitchRing.Frame.Arithmetic.orbit_sign
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.decode_twist
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.orbit_total
