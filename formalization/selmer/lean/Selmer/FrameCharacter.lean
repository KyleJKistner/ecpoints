import Selmer.FrameReduction
import Selmer.SwitchSigned

/-!
# Arithmetic character conventions in the simultaneous frame

The arithmetic character is χ + ∑ eᵢψᵢ, written additively. The negative
sign occurs once in the baseline and once on each switch direction.
We evaluate on integral vectors, the finite group algebra and every
level of the geometric primary group. No assumption on the independence
of the ψᵢ or the exact order of the reduced root is needed.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open Matrix Multiplicative Additive

variable {p : ℕ} [NeZero p] {Γ ι : Type*} [Group Γ]
  {J k : Type} [CommRing J] [StarRing J] [Field k] (C : Cyclo.Data J k p)
  (χ : Additive Γ →+ Fin p) (ψ : ι → Additive Γ →+ Fin p)

/-- Inverse switch in every direction. -/
def ν : Γ →* Switches ι p where
  toFun g := ofAdd (fun i => -(ψ i (ofMul g)))
  map_one' := by
    apply toAdd.injective
    funext i
    change -(ψ i 0) = 0
    rw [map_zero,neg_zero]
  map_mul' g h := by
    apply toAdd.injective
    funext i
    change -(ψ i (ofMul g + ofMul h)) = -(ψ i (ofMul g)) + -(ψ i (ofMul h))
    rw [map_add,neg_add]

theorem unchanged (g : Γ) :
    ν ψ g = 1 ↔ ∀ i, ψ i (ofMul g) = 0 := by
  rw [← toAdd.injective.eq_iff,funext_iff]
  exact forall_congr' (fun i => neg_eq_zero)

open DualNumber TrivSqZeroExt in
theorem prefix_total {R : Type*} [CommRing R] [Fintype ι] (t : ι → R[ε])
    (square : ∀ i, t i ^ 2 = 0) (hp : (p : R[ε]) = 0) (h : ι) (eps : t h = ε)
    (other : ∀ i, i ≠ h → (t i).snd = 0) (g : Γ) :
    («prefix» t square hp (ν ψ g)).snd =
      -((ψ h (ofMul g)).val : R) * («prefix» t square hp (ν ψ g)).fst :=
  prefix_signed t square hp h eps other (ν ψ g) (ψ h (ofMul g)) rfl

omit [NeZero p] in
/-- Exponent addition takes place modulo p in the arithmetic character. -/
theorem exp_sum (x y : Fin p) : C.u ^ (x+y).val = C.u ^ x.val * C.u ^ y.val := by
  rw [Fin.val_add,← pow_add]
  let n := x.val + y.val
  calc
    _ = C.u ^ (n % p + p * (n / p)) := by rw [pow_add,pow_mul,C.root,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

def negative : Γ →* J where
  toFun g := C.u ^ (-(χ (ofMul g))).val
  map_one' := by
    change C.u ^ (-(χ 0)).val = 1
    rw [map_zero,neg_zero,Fin.val_zero,pow_zero]
  map_mul' g h := by
    change C.u ^ (-(χ (ofMul g + ofMul h))).val = _
    rw [map_add,neg_add,exp_sum]

theorem negative_unitary (g : Γ) :
    negative C χ g * star (negative C χ g) = 1 := by
  change C.u ^ (-(χ (ofMul g))).val * star (C.u ^ (-(χ (ofMul g))).val) = 1
  rw [star_pow,← mul_pow,C.unitary,one_pow]

variable (B : Γ →* Matrix Two Two J)

def baseline : Γ →* Matrix Two Two J where
  toFun g := negative C χ g • B g
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' g h := by
    rw [map_mul,map_mul,Matrix.smul_mul,Matrix.mul_smul,MulAction.mul_smul]

theorem baseline_eq {a : Γ →* Matrix Two Two J} (h : ∀ g, a g = negative C χ g • B g) :
    a = baseline C χ B := MonoidHom.ext h

theorem hasDet (d : Γ →* J)
    (fixed : ∀ g i j, star (B g i j) = B g i j)
    (det : ∀ g, d g = B g 0 0 * B g 1 1 - B g 0 1 * B g 1 0) :
    HasDet (baseline C χ B) d :=
  fun g => ⟨_,_,negative_unitary C χ g,fixed g,rfl,det g⟩

variable [Fintype ι] (e : ι → Fin p)

def total : Additive Γ →+ Fin p where
  toFun g := χ g + ∑ i, e i * ψ i g
  map_zero' := by simp
  map_add' g h := by
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    abel

theorem total_apply (g : Γ) :
    total χ ψ e (ofMul g) = χ (ofMul g) + ∑ i, e i * ψ i (ofMul g) := rfl


theorem scalar_total (g : Γ) :
    character C.root e (ν ψ g) * negative C χ g = negative C (total χ ψ e) g := by
  change C.u ^ (∑ i, -(ψ i (ofMul g)) * e i).val * C.u ^ (-(χ (ofMul g))).val =
    C.u ^ (-(total χ ψ e (ofMul g))).val
  rw [← exp_sum,total_apply,neg_add,add_comm]
  simp only [neg_mul,Finset.sum_neg_distrib]
  exact congrArg (fun a : Fin p => C.u ^ (-(χ (ofMul g)) + -a).val)
    (Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

theorem integral_total (g : Γ) (x : Two → J) :
    specialized (baseline C χ B) (ν ψ) (character C.root e) g x =
      negative C (total χ ψ e) g • (B g *ᵥ x) := by
  change character C.root e (ν ψ g) • ((negative C χ g • B g) *ᵥ x) = _
  rw [Matrix.smul_mulVec_assoc,← MulAction.mul_smul,scalar_total]

theorem residual_total (g : Γ) :
    reduce (baseline C (total χ ψ e) B) C.ρ g = reduce B C.ρ g := by
  apply Matrix.ext
  intro i j
  change C.ρ (C.u ^ (-(total χ ψ e (ofMul g))).val * B g i j) = C.ρ (B g i j)
  rw [map_mul,map_pow,C.u_one,one_pow,one_mul]

theorem finite_total (m : ℕ) (g : Γ) (x : Two → C.R m) :
    specialized (reduce (baseline C χ B) (C.fJ m)) (ν ψ)
      (character (C.reduced_root m) e) g x =
    C.fJ m (negative C (total χ ψ e) g) • (reduce B (C.fJ m) g *ᵥ x) := by
  classical
  have scale : reduce (baseline C χ B) (C.fJ m) g =
      C.fJ m (negative C χ g) • reduce B (C.fJ m) g :=
    Matrix.ext fun i j => map_mul (C.fJ m) _ (B g i j)
  have lift : character (C.reduced_root m) e (ν ψ g) =
      C.fJ m (character C.root e (ν ψ g)) := (character_lift C.root (C.fJ m) e _).symm
  change character (C.reduced_root m) e (ν ψ g) •
    (reduce (baseline C χ B) (C.fJ m) g *ᵥ x) = _
  rw [scale,Matrix.smul_mulVec_assoc,← MulAction.mul_smul,lift,← map_mul,scalar_total]

/-- The same convention after evaluating a vector over the actual group ring. -/
theorem universal_total [DecidableEq ι] (m : ℕ) (g : Γ)
    (x : Two → Frame.B C m ι) :
    vector (character (C.reduced_root m) e)
      (universal (reduce (baseline C χ B) (C.fJ m)) (ν ψ) g x) =
    C.fJ m (negative C (total χ ψ e) g) •
      (reduce B (C.fJ m) g *ᵥ vector (character (C.reduced_root m) e) x) := by
  rw [SwitchRing.action,finite_total]

open KummerPreimage KummerPreimage.Tower

/-- The primary group is exhausted by the points in this formula.
The power m controls the finite action. The representative level n in
the primary group is arbitrary, including n greater than m. -/
theorem divisible_total {E : Type} [AddCommGroup E] {geom : Γ →* AddMonoid.End E}
    {N : Γ → Filter Γ} {W : Tower C.π (integral (baseline C χ B)) N geom}
    (c : W.Compatible) (m n : ℕ) (g : Γ) (x : Two → J) :
    (geometricLayers c (atLevel C (baseline C χ B) (ν ψ) m)
      (atResidue C (baseline C χ B))).twisted (character C.root e) g (pointAt c n x) =
    pointAt c n (negative C (total χ ψ e) g • (B g *ᵥ x)) := by
  have base : primaryAction c g (pointAt c n x) =
      pointAt c n (integral (baseline C χ B) g x) := Subtype.ext (W.act n g x).symm
  change character C.root e (ν ψ g) • primaryAction c g (pointAt c n x) = _
  rw [base,scalar_at,← integral_total]
  change pointAt c n (character C.root e (ν ψ g) •
    ((1 : J) • (baseline C χ B g *ᵥ x))) = _
  rw [one_smul]
  rfl

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.unchanged
#print axioms Selmer.SwitchRing.Frame.Arithmetic.prefix_total
#print axioms Selmer.SwitchRing.Frame.Arithmetic.negative_unitary
#print axioms Selmer.SwitchRing.Frame.Arithmetic.hasDet
#print axioms Selmer.SwitchRing.Frame.Arithmetic.scalar_total
#print axioms Selmer.SwitchRing.Frame.Arithmetic.integral_total
#print axioms Selmer.SwitchRing.Frame.Arithmetic.residual_total
#print axioms Selmer.SwitchRing.Frame.Arithmetic.finite_total
#print axioms Selmer.SwitchRing.Frame.Arithmetic.universal_total
#print axioms Selmer.SwitchRing.Frame.Arithmetic.divisible_total
