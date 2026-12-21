import Selmer.SwitchMatrix

/-!
# Substitution of switch characters over a new coefficient ring

First map the coefficients of the group algebra, then evaluate the
character. The resulting map on column vectors intertwines the universal
action with the corresponding twisted representation, even when the
coefficient homomorphism is not surjective.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Normalize Boundary ContinuousFibre

variable {R C G : Type*} [CommRing R] [CommRing C] [CommGroup G]
  [Fintype G] [DecidableEq G]

/-- Change the coefficients of a finite group algebra entry by entry. -/
def coeffMap (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (φ : R →+* C) :
    GroupRing R G →+* GroupRing C G where
  toFun x := fun g => φ (coeff x g)
  map_zero' := ext fun _ => map_zero φ
  map_one' := by
    apply ext
    intro g
    change φ (coeff (term 1 1) g) = coeff (term 1 1) g
    by_cases h : g = 1 <;> simp [h]
  map_add' x y := ext fun g => map_add φ (coeff x g) (coeff y g)
  map_mul' x y := by
    apply ext
    intro g
    change φ (coeff (x*y) g) = ∑ i, φ (coeff x i) * φ (coeff y (i⁻¹*g))
    simp only [coeff_mul,map_sum,map_mul]

section Evaluation
variable (φ : R →+* C) (χ : G →* C)

@[simp] theorem coeffMap_term (g : G) (a : R) :
    coeffMap G φ (term g a) = term g (φ a) := by
  apply ext
  intro i
  change φ (coeff (term g a) i) = _
  by_cases e : i = g <;> simp [e]

/-- Substitute φ on the coefficients and χ on the group elements. -/
def evalOver : GroupRing R G →+* C := (eval χ).comp (coeffMap G φ)

@[simp] theorem evalOver_term (g : G) (a : R) :
    evalOver φ χ (term g a) = φ a * χ g := by
  rw [evalOver,RingHom.comp_apply,coeffMap_term,eval_term]

@[simp] theorem evalOver_scalar (a : R) : evalOver φ χ (scalar G a) = φ a := by
  change evalOver φ χ (term 1 a) = _
  rw [evalOver_term,map_one,mul_one]

@[simp] theorem evalOver_gen (g : G) : evalOver φ χ (gen R g) = χ g := by
  change evalOver φ χ (term g 1) = _
  rw [evalOver_term,map_one,one_mul]

theorem evalOver_surjective (hφ : Function.Surjective φ) :
    Function.Surjective (evalOver φ χ) := by
  intro y
  obtain ⟨x,rfl⟩ := hφ y
  exact ⟨scalar G x,evalOver_scalar φ χ x⟩

theorem evalOver_id : evalOver (RingHom.id C) χ = eval χ := by
  apply RingHom.ext
  intro x
  induction x using induction_on with
  | single g a => rw [evalOver_term,eval_term,RingHom.id_apply]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem evalOver_comp {D : Type*} [CommRing D] (f : C →+* D) :
    f.comp (evalOver φ χ) = evalOver (f.comp φ) (f.toMonoidHom.comp χ) := by
  apply RingHom.ext
  intro x
  induction x using induction_on with
  | single g a =>
    rw [RingHom.comp_apply,evalOver_term,evalOver_term,map_mul]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem evalOver_star [StarRing R] [StarRing C]
    (hφ : ∀ a, φ (star a) = star (φ a)) (unitary : ∀ g, χ g⁻¹ = star (χ g))
    (x : GroupRing R G) : evalOver φ χ (star x) = star (evalOver φ χ x) := by
  induction x using induction_on with
  | single g a => rw [star_term,evalOver_term,evalOver_term,hφ,unitary,star_mul,mul_comm]
  | add x y hx hy => rw [star_add,map_add,map_add,star_add,hx,hy]

theorem evalOver_residue {k : Type*} [Field k] (red : C →+* k) (ρ : R →+* k)
    (h : ∀ x, red (φ x) = ρ x) (trivial : ∀ g, red (χ g) = 1) :
    red.comp (evalOver φ χ) = residue G ρ := by
  apply RingHom.ext
  intro x
  induction x using induction_on with
  | single g a =>
    rw [RingHom.comp_apply,evalOver_term,map_mul,h,trivial,mul_one,residue_term]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

variable {I : Type*}

/-- Apply the substitution separately to each coordinate. -/
abbrev vectorOver := (mapVector (ι := I) (evalOver φ χ)).toAddMonoidHom

@[simp] theorem vectorOver_apply (x : I → GroupRing R G) (i : I) :
    vectorOver φ χ x i = evalOver φ χ (x i) := rfl

theorem vectorOver_smul (r : GroupRing R G) (x : I → GroupRing R G) :
    vectorOver φ χ (r • x) = evalOver φ χ r • vectorOver φ χ x :=
  (mapVector (evalOver φ χ)).map_smulₛₗ r x

end Evaluation

open Matrix
variable {Γ I : Type*} [Group Γ] [Fintype I] [DecidableEq I]
  (a : Γ →* Matrix I I R) (ν : Γ →* G) (φ : R →+* C) (χ : G →* C)

/-- The target twist uses the entrywise image of the baseline representation. -/
def specializedOver : Γ →* Module.End C (I → C) :=
  twist (φ.mapMatrix.toMonoidHom.comp a) (χ.comp ν)

theorem actionOver (g : Γ) (x : I → GroupRing R G) :
    vectorOver φ χ (universal a ν g x) = specializedOver a ν φ χ g (vectorOver φ χ x) := by
  change (evalOver φ χ) ∘ (gen R (ν g) • ((a g).map (scalar G) *ᵥ x)) =
    χ (ν g) • ((a g).map φ *ᵥ ((evalOver φ χ) ∘ x))
  have h : ((a g).map (scalar G)).map (evalOver φ χ) = (a g).map φ :=
    Matrix.ext fun _ _ => evalOver_scalar φ χ _
  have e := RingHom.map_mulVec (evalOver φ χ) ((a g).map (scalar G)) x
  rw [h] at e
  funext i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,evalOver_gen,e]

variable {S : Type*} {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)} (F : Diagram A (universal a ν) N O)
  (H : Diagram A (specializedOver a ν φ χ) N O)

/-- Positive-term compatibility suffices for the map of actual fibres. -/
theorem morphismOver
    (one : ∀ v x, x ∈ (F.pos v).u1 → (fun g => vectorOver φ χ (x g)) ∈ (H.pos v).u1)
    (two : ∀ v z, z ∈ (F.pos v).u2 → (fun g h => vectorOver φ χ (z g h)) ∈ (H.pos v).u2) :
    FibreMorphism.Data F H (evalOver φ χ) (vectorOver φ χ) where
  smul := vectorOver_smul φ χ
  act := actionOver a ν φ χ
  reduce₁ := one
  reduce₂ := two

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.evalOver
#print axioms Selmer.SwitchRing.evalOver_term
#print axioms Selmer.SwitchRing.evalOver_scalar
#print axioms Selmer.SwitchRing.evalOver_gen
#print axioms Selmer.SwitchRing.evalOver_star
#print axioms Selmer.SwitchRing.evalOver_residue
#print axioms Selmer.SwitchRing.vectorOver_smul
#print axioms Selmer.SwitchRing.actionOver
#print axioms Selmer.SwitchRing.morphismOver
