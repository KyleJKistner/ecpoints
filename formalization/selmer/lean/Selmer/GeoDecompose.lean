import Selmer.GeoPivot

/-!
# A diagonal decomposition from finitely many generators

Induction on a finite generating set splits off a cyclic factor of
least relation valuation. Unit relations are discarded. No decomposition
or minimality of the input generating set is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Uniformizer
open KummerControl

variable {R Y : Type*} [CommRing R] [AddCommGroup Y] [Module R Y] {π : R}
  {I J : Type}

def free (π : R) (I : Type) : (I → R) ≃ₗ[R] Diagonal.group π (Fin.elim0 : Fin 0 → ℕ) I where
  toFun v := (v,0)
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun i => Fin.elim0 i)
  map_add' _ _ := Prod.ext rfl (zero_add _).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm

def remove (π : R) (Y : Type*) [AddCommGroup Y] [Module R Y] :
    (cyclic π 0 × Y) ≃ₗ[R] Y where
  toFun v := v.2
  invFun y := (0,y)
  left_inv v := Prod.ext (by
    change (0 : cyclic π 0) = v.1
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective v.1
    rw [← hx,eq_comm,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,pow_zero]
    exact one_dvd _) rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def prepend (n : I → ℕ) (m : ℕ) : Option I → ℕ
  | none => m
  | some i => n i

def append (π : R) (n : I → ℕ) (m : ℕ) (J : Type) :
    (cyclic π (m+1) × Diagonal.group π n J) ≃ₗ[R] Diagonal.group π (prepend n m) J where
  toFun v := (v.2.1,fun | none => v.1 | some i => v.2.2 i)
  invFun w := (w.2 none,w.1,fun i => w.2 (some i))
  left_inv _ := rfl
  right_inv _ := Prod.ext rfl (funext fun i => by cases i <;> rfl)
  map_add' _ _ := Prod.ext rfl (funext fun i => by cases i <;> rfl)
  map_smul' _ _ := Prod.ext rfl (funext fun i => by cases i <;> rfl)

def Decomposes (π : R) (Y : Type*) [AddCommGroup Y] [Module R Y] : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (n : I → ℕ),
    Nonempty (Y ≃ₗ[R] Diagonal.group π n J)

theorem decompose (U : Uniformizer π) [Fintype I] (f : (I → R) →ₗ[R] Y)
    (onto : Function.Surjective f) : Decomposes π Y := by
  classical
  generalize hd : Fintype.card I = d
  induction d using Nat.strong_induction_on generalizing I Y with
  | h d ih =>
    by_cases hinj : Function.Injective f
    · exact ⟨Fin 0,I,inferInstance,inferInstance,Fin.elim0,
        ⟨(LinearEquiv.ofBijective f ⟨hinj,onto⟩).symm.trans (free π I)⟩⟩
    obtain ⟨i,m,v,hi,hv,divides⟩ := pivot f U hinj
    let g := f ∘ₗ insertZero i
    have lt : Fintype.card {j : I // j ≠ i} < d := by
      rw [← hd]
      exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
    obtain ⟨B,C,hB,hC,n,⟨e⟩⟩ := ih _ lt g.rangeRestrict (LinearMap.range_eq_top.mp g.range_rangeRestrict) rfl
    let equiv := (split f i m v onto hi hv divides).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl R (cyclic π m)) e)
    cases m with
    | zero => exact ⟨B,C,hB,hC,n,⟨equiv.trans (remove π _)⟩⟩
    | succ m => exact ⟨Option B,C,inferInstance,hC,prepend n m,
        ⟨equiv.trans (append π n m C)⟩⟩

end Selmer.KummerPreimage.Uniformizer

#print axioms Selmer.KummerPreimage.Uniformizer.decompose
