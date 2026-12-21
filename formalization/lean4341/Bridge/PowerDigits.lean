import PrimitiveInput

/-!
# Induction on the entries of a lifted frame

A property of either columns or scalars which is closed under
subtraction and rotation is generated modulo π^m by the basis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 5800
namespace ECPoints.Global.PrimitivePair
open Selmer KummerPreimage SwitchRing.Frame

variable {J k : Type} [CommRing J] [StarRing J] [Field k]
  {N : ℕ} (C : Cyclo.Data J k N) (digits : Digits C.π) (m : ℕ)


include digits in
theorem scalar_induction (P : J → Prop) (one : P 1)
    (sub : ∀ x y, P x → P y → P (x-y))
    (rot : ∀ x, P x → P (C.u*x)) (kill : ∀ x, P (C.π^m*x)) (x : J) : P x := by
  have zero : P 0 := by simpa only [sub_self] using sub _ _ one one
  have add (x y) (hx : P x) (hy : P y) : P (x+y) := by
    simpa only [zero_sub,sub_neg_eq_add] using sub _ _ hx (sub _ _ zero hy)
  let U : AddSubgroup J := {
    carrier := P
    zero_mem' := zero
    add_mem' := fun hx hy => add _ _ hx hy
    neg_mem' := by
      intro y hy
      change P (-y)
      simpa only [zero_sub] using sub _ _ zero hy }
  have step (z) (hz : P z) : P (C.π * z) := by
    change P ((C.u-1)*z)
    rw [sub_mul,one_mul]
    exact sub _ _ (rot _ hz) hz
  have powers (i : ℕ) : P (C.π^i) := by
    induction i with
    | zero => rwa [pow_zero]
    | succ i ih => rw [pow_succ']; exact step _ ih
  have claim (j i : ℕ) (eq : i+j = m) (y : J) : P (C.π^i*y) := by
    induction j generalizing i y with
    | zero =>
      have h : i = m := by omega
      rw [h]
      exact kill y
    | succ j ih =>
      obtain ⟨z,t,rfl⟩ := digits y
      rw [mul_add,← mul_assoc (C.π^i) C.π,← pow_succ,mul_comm _ (z : J),
        ← zsmul_eq_mul]
      exact add _ _ (U.zsmul_mem (show C.π^i ∈ U from powers i) z) (ih _ (by omega) t)
  simpa using claim m 0 (by omega) x


include digits in
theorem vector_induction (P : (Two → J) → Prop) (start : ∀ i, P (Pi.single i 1))
    (sub : ∀ x y, P x → P y → P (x-y))
    (rot : ∀ x, P x → P (C.u • x)) (kill : ∀ x, P (C.π^m • x)) (x : Two → J) : P x := by
  have one (i : Two) : P (x i • Pi.single i (1 : J)) := by
    refine scalar_induction C digits m (fun r => P (r • Pi.single i 1)) ?_ ?_ ?_ ?_ _
    · rw [one_smul]; exact start i
    · intro r s hr hs
      rw [sub_smul]
      exact sub _ _ hr hs
    · intro r hr
      rw [mul_smul]
      exact rot _ hr
    · intro r
      rw [mul_smul]
      exact kill _
  have zero : P 0 := by simpa only [sub_self] using sub _ _ (start 0) (start 0)
  have eq : x = x 0 • Pi.single 0 (1 : J) + x 1 • Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  rw [eq]
  simpa only [zero_sub,sub_neg_eq_add] using sub _ _ (one 0) (sub _ _ zero (one 1))

def factor {Z : Type*} [AddCommGroup Z] (f : J →+ Z)
    (hf : ∀ s, C.π^m ∣ s → f s = 0) : C.R m →+ Z :=
  AddMonoidHom.liftOfRightInverseAux (C.fJ m).toAddMonoidHom
    (Function.surjInv (C.onto m)) (Function.rightInverse_surjInv (C.onto m)) f
      (fun s hs => hf s ((C.ker m s).mp hs))

theorem factor_apply {Z : Type*} [AddCommGroup Z] (f : J →+ Z)
    (hf : ∀ s, C.π^m ∣ s → f s = 0) (x : J) :
    factor C m f hf (C.fJ m x) = f x :=
  AddMonoidHom.liftOfRightInverseAux_comp_apply ..

end ECPoints.Global.PrimitivePair

#print axioms ECPoints.Global.PrimitivePair.vector_induction
#print axioms ECPoints.Global.PrimitivePair.factor_apply
