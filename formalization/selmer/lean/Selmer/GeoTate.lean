import Selmer.GeoOrder

/-!
# The geometric Tate lattice

Take compatible sequences whose zeroth entry vanishes. Coefficients act
by approximation at each finite level. If the n-th coordinate vanishes,
dropping the first n entries divides the sequence by π^n.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.LocalOrder
open Primitive

variable {R S A : Type*} [CommRing R] [CommRing S] [AddCommGroup A] [Module S A]
  {π : R} (O : LocalOrder π S)

def sequences (A : Type*) [AddCommGroup A] [Module S A] : AddSubgroup (ℕ → A) where
  carrier := {x | x 0 = 0 ∧ ∀ n, O.σ • x (n+1) = x n}
  zero_mem' := ⟨rfl,fun _ => smul_zero _⟩
  add_mem' := fun hx hy => ⟨by rw [Pi.add_apply,hx.1,hy.1,add_zero],
    fun n => by rw [Pi.add_apply,Pi.add_apply,smul_add,hx.2,hy.2]⟩
  neg_mem' := fun hx => ⟨by rw [Pi.neg_apply,hx.1,neg_zero],
    fun n => by rw [Pi.neg_apply,Pi.neg_apply,smul_neg,hx.2]⟩

abbrev Tate (A : Type*) [AddCommGroup A] [Module S A] := ↥(O.sequences A)

def atLevel (n : ℕ) : O.Tate A →+ A where
  toFun x := x.val n
  map_zero' := rfl
  map_add' _ _ := rfl

theorem step_pow (x : O.Tate A) (m n : ℕ) : O.σ ^ n • x.val (m+n) = x.val m := by
  induction n with
  | zero => rw [pow_zero,one_smul,Nat.add_zero]
  | succ n ih =>
    rw [pow_succ,mul_smul,← Nat.add_assoc,x.property.2,ih]

theorem killed (n : ℕ) (x : O.Tate A) : O.σ ^ n • x.val n = 0 := by
  simpa only [zero_add,x.property.1] using O.step_pow x 0 n

instance scalar : SMul R (O.Tate A) where
  smul r x := ⟨fun n => O.approx n r • x.val n,
    by dsimp only; rw [x.property.1,smul_zero],
    fun n => by dsimp only; rw [smul_comm,x.property.2,O.act_level _ _ _ (O.killed n x)]⟩

theorem scalar_apply (n : ℕ) (r : R) (x : O.Tate A) :
    (r • x).val n = O.approx n r • x.val n := rfl

theorem scalar_order (s : S) (x : O.Tate A) (n : ℕ) :
    (O.f s • x).val n = s • x.val n :=
  O.act_eq n (O.f s) s (by rw [sub_self]; exact dvd_zero _) _ (O.killed n x)

instance module : Module R (O.Tate A) where
  one_smul x := Subtype.ext (funext fun n => by
    rw [← map_one O.f,O.scalar_order,one_smul])
  mul_smul r s x := Subtype.ext (funext fun n => O.act_mul n r s _ (O.killed n x))
  smul_zero r := Subtype.ext (funext fun n => smul_zero (O.approx n r))
  smul_add r x y := Subtype.ext (funext fun n => smul_add (O.approx n r) (x.val n) (y.val n))
  add_smul r s x := Subtype.ext (funext fun n => O.act_add n r s _ (O.killed n x))
  zero_smul x := Subtype.ext (funext fun n => by
    rw [← map_zero O.f,O.scalar_order,zero_smul]; rfl)

theorem scalar_uniformizer (n : ℕ) (x : O.Tate A) : (π • x).val n = O.σ • x.val n := by
  simpa only [O.uniform] using O.scalar_order O.σ x n

theorem scalar_power (n m : ℕ) (x : O.Tate A) :
    (π ^ m • x).val n = O.σ ^ m • x.val n := by
  simpa only [map_pow,O.uniform] using O.scalar_order (O.σ ^ m) x n

theorem kernel (n : ℕ) (x : O.Tate A) :
    O.atLevel n x = 0 ↔ ∃ z, x = π ^ n • z := by
  constructor
  · intro hx
    let z : O.Tate A := ⟨fun m => x.val (m+n),by dsimp only; rw [zero_add]; exact hx,
      fun m => by dsimp only; rw [show m+1+n=m+n+1 by omega]; exact x.property.2 _⟩
    exact ⟨z,Subtype.ext (funext fun m => by
      rw [O.scalar_power]
      exact (O.step_pow x m n).symm)⟩
  · rintro ⟨z,rfl⟩
    exact (O.scalar_power n n z).trans (O.killed n z)

def isogeny (A : Type*) [AddCommGroup A] [Module S A] : AddMonoid.End A where
  toFun x := O.σ • x
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

theorem complete (b : ℕ → A) (hb : ∀ n, (O.isogeny A ^ n) (b n) = 0)
    (step : ∀ n, O.isogeny A (b (n+1)) = b n) :
    ∃ x : O.Tate A, ∀ n, O.atLevel n x = b n :=
  ⟨⟨b,by have h := hb 0; rw [pow_zero] at h; exact h,step⟩,fun _ => rfl⟩

end Selmer.KummerPreimage.LocalOrder

#print axioms Selmer.KummerPreimage.LocalOrder.module
#print axioms Selmer.KummerPreimage.LocalOrder.scalar_uniformizer
#print axioms Selmer.KummerPreimage.LocalOrder.kernel
#print axioms Selmer.KummerPreimage.LocalOrder.complete
