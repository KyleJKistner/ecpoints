import Selmer.FrameArithmetic

/-!
# Converting the ordinary p-division tower to the cyclotomic tower

Let σ = u - 1 in the geometric order. For σw = p, send a compatible
sequence x of p-division points to the sequence w^n • j(x n), where
j is an additive map of point groups. The change of scalars is forced
by integer digits, even if j is only additive.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open KummerPreimage KummerPreimage.Tower

variable {J k A : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p : ℕ} {C : Cyclo.Data J k p} [AddCommGroup A] [Module C.order A]
  {Γ E R T : Type*} [Group Γ] [AddCommGroup E] [CommRing R]
  [AddCommGroup T] [Module R T]
  {M : Γ →* AddMonoid.End A} {N : Γ → Filter Γ}
  {H : Γ →* AddMonoid.End E} {L : Γ →* Module.End R T}
  (D : C.Geometric M N Two)
  (w : C.order) (hw : C.uniformInOrder * w = p)

include hw in
theorem p_at (n : ℕ) (x : D.T) :
    D.O.atLevel (n+1) (p • x) = w • D.O.atLevel n x := by
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul C.order,← hw,mul_smul,smul_comm]
  exact congrArg (fun t : A => w • t) (x.property.2 n)

variable (f : R →+* J) (digits : Digits (p : R))

include hw digits in
theorem scalar_forced (F : T →+ D.T) (r : R) (x : T) :
    F (r • x) = f r • F x := by
  apply Subtype.ext
  funext n
  change D.O.atLevel n (F (r • x)) = D.O.atLevel n (f r • F x)
  induction n generalizing r with
  | zero => exact (F (r • x)).property.1.trans (f r • F x).property.1.symm
  | succ n ih =>
    obtain ⟨i,t,rfl⟩ := digits r
    rw [map_add f,map_intCast,map_mul f,map_natCast,add_smul,add_smul,mul_smul,mul_smul,
      Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul,map_add F,map_zsmul,map_nsmul,map_add,map_add,
      p_at D w hw,p_at D w hw,ih]


variable (W : Tower (p : R) L N H) (phi : ∀ x, W.φ x = p • x) (j : E →+ A)

def divisionMap : T →+ D.T where
  toFun x := ⟨fun n => w ^ n • j (W.t n x),
    by
      have z := W.killed 0 x
      rw [pow_zero] at z
      change W.t 0 x = 0 at z
      dsimp only
      rw [z,map_zero,smul_zero],
    fun n => by
      have d := W.step n x
      rw [phi] at d
      change C.uniformInOrder • w ^ (n+1) • j (W.t (n+1) x) = w ^ n • j (W.t n x)
      rw [← d,map_nsmul,← Nat.cast_smul_eq_nsmul C.order,← hw,pow_succ,
        mul_smul,smul_comm C.uniformInOrder (w ^ n),mul_smul]⟩
  map_add' x y := Subtype.ext (funext fun n => by
    change w ^ n • j (W.t n (x+y)) = w ^ n • j (W.t n x) + w ^ n • j (W.t n y)
    rw [map_add,map_add,smul_add])
  map_zero' := Subtype.ext (funext fun n => by
    change w ^ n • j (W.t n 0) = 0
    rw [map_zero,map_zero,smul_zero])

def divisionLinear : T →ₛₗ[f] D.T where
  __ := divisionMap D w hw W phi j
  map_smul' := scalar_forced D w hw f digits _


variable (b : (Two → R) ≃ₗ[R] T) (equiv : ∀ g x, M g (j x) = j (H g x))

def inducedColumns (i : Two) : D.T := divisionMap D w hw W phi j (b (Pi.single i 1))

theorem induced_value (i : Two) (n : ℕ) :
    (inducedColumns D w hw W phi j b i).val n = w ^ n • j (W.t n (b (Pi.single i 1))) := rfl

include equiv in
theorem division_act (g : Γ) (x : T) (n : ℕ) :
    M g ((divisionMap D w hw W phi j x).val n) =
      (divisionMap D w hw W phi j (L g x)).val n := by
  change M g (w ^ n • j (W.t n x)) = w ^ n • j (W.t n (L g x))
  rw [C.commute_order _ (D.commute _), equiv, W.act]

include hw digits in
theorem division_sum (x : T) :
    divisionMap D w hw W phi j x =
    ∑ i, f (b.symm x i) • inducedColumns D w hw W phi j b i := by
  have split : x = ∑ i, b.symm x i • b (Pi.single i 1) := by
    rw [Fin.sum_univ_two,← expand_two b,b.apply_symm_apply]
  conv => lhs; rw [split,map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    scalar_forced D w hw f digits _ (b.symm x i) (b (Pi.single i 1))

include equiv digits in
theorem induced_agree [NeZero p] :
    ColumnsAgree b L f D (inducedColumns D w hw W phi j b) 0 := by
  intro g i n
  simp only [AddMonoidHom.zero_apply,neg_zero,Fin.val_zero,pow_zero,one_smul]
  have h := congrArg (D.O.atLevel (A := A) n)
    (division_sum D w hw f digits W phi j b (L g (b (Pi.single i 1))))
  rw [map_sum] at h
  exact (division_act D w hw W phi j equiv g (b (Pi.single i 1)) n).trans h

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.scalar_forced
#print axioms Selmer.SwitchRing.Frame.Arithmetic.induced_value
#print axioms Selmer.SwitchRing.Frame.Arithmetic.induced_agree
