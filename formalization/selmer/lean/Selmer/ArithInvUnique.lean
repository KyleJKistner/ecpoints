import Selmer.ArithInvSpan

/-!
# Canonical normalization at a specified integral class

The compact trace is determined on all continuous cycles by its value on
one chosen integral class at the designated place. This uses residual
exactness and global H³ vanishing. It applies to every extension to raw
tables. In particular all local invariants are determined exactly.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre RawFibre ScalarRealization
  ScalarRealization.Compact ResidualRows Subcomplex

variable {Γ S R k : Type*} [CommRing R] [Field k] [Group Γ]
  {θ : R →+* k} {t : R} {ω : Γ →* R} {χ : Γ →* k}
  {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  {H : Conditions χ N} {K : ∀ v, Conditions (χ.comp (A.loc v)) (O v)}

namespace Control
variable {n : ℕ} {θ : ZMod n →+* k} {t : ZMod n} {ω : Γ →* ZMod n}
variable [Fintype S] [DecidableEq S] (C : Control (A := A) θ ω H K) (D : Step θ t)
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ x : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (C.cont v) x) = 0)
  (ex : Exact H K C.cont I) (van : Vanishing χ N)

include D recip ex van in
theorem spans_at (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (unit : I v ((K v).cls ⟨_,MixedTrace.reduce_cycle θ C.char v z⟩) = 1) :
    Spans A ω N O (A.atPlace v z.val) := by
  let σ := Data.ofLocal A H K C.cont I recip
  have e : σ.base (top A θ (A.atPlace v z.val)) = 1 := by
    rw [top_place,σ.base_value]
    exact (Data.ofLocal_inv A H K C.cont I recip v
      ⟨_,MixedTrace.reduce_cycle θ C.char v z⟩).trans unit
  apply C.spans D (local_closed v z)
  have hz : top A θ (A.atPlace v z.val) ∈ Z A χ N O := by
    rw [top_place]
    have red : (fun g h => θ (z.val g h)) ∈
        MixedTrace.cycles (χ.comp (A.loc v)) (O v) :=
      (mem_cycles.mp (MixedTrace.reduce_cycle θ C.char v z))
    exact local_closed v ⟨_,red⟩
  refine ⟨hz,fun x hx => ⟨σ.base x,?_⟩⟩
  apply scalar_kernel H K C.cont I recip van ex
    ((Z A χ N O).sub_mem hx ((Z A χ N O).smul_mem _ hz))
  change σ.base _ = 0
  rw [map_sub,map_smul,e,smul_eq_mul,mul_one,sub_self]
end Control

namespace Spans
variable {z : A.Top R} (gen : Spans A ω N O z)
    {f g : A.Top R →ₗ[R] R} (hf : Descends A ω f N O) (hg : Descends A ω g N O)

include gen hf hg in
theorem unique (same : f z = g z) {x : A.Top R} (hx : x ∈ Z A ω N O) :
    f x = g x := by
  obtain ⟨a,ha⟩ := gen.2 _ hx
  have ef := zero_on_B hf ha
  have eg := zero_on_B hg ha
  rw [map_sub,map_smul,same,sub_eq_zero] at ef
  rw [map_sub,map_smul,sub_eq_zero] at eg
  exact ef.trans eg.symm

include gen hf in
theorem subtract (one : f z = 1) {x : A.Top R} (hx : x ∈ Z A ω N O) :
    x - f x • z ∈ B A ω N O := by
  obtain ⟨a,ha⟩ := gen.2 _ hx
  have e := zero_on_B hf ha
  rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_eq_zero] at e
  rwa [e]

include gen hf in
theorem kernel (one : f z = 1) {x : A.Top R} (hx : x ∈ Z A ω N O) :
    f x = 0 ↔ x ∈ B A ω N O := by
  refine ⟨fun h => ?_,zero_on_B hf⟩
  simpa only [h,zero_smul,sub_zero] using gen.subtract hf one hx

def equiv (one : f z = 1) : H3 A ω N O ≃ₗ[R] R :=
  let m := f.domRestrict (Z A ω N O)
  let e : (B A ω N O).comap (Z A ω N O).subtype = LinearMap.ker m :=
    Submodule.ext fun x => (gen.kernel hf one x.property).symm
  (Submodule.quotEquivOfEq _ _ e).trans (m.quotKerEquivOfSurjective (by
    intro r
    refine ⟨r • ⟨_,gen.1⟩,?_⟩
    change f (r • z) = r
    rw [map_smul,one,smul_eq_mul,mul_one]))

theorem equiv_apply (one : f z = 1) (x : Z A ω N O) :
    gen.equiv hf one (Submodule.Quotient.mk x) = f x.val := rfl

variable [Fintype S] [DecidableEq S] {v : S}
    {b : MixedTrace.cycles (ω.comp (A.loc v)) (O v)}
    (h : Spans A ω N O (A.atPlace v b.val)) (inj : MixedTrace.SelfInjective R)
    (T U : MixedTrace.Data A ω N O)

include h inj in
theorem inv_eq (same : T.inv v b = U.inv v b)
    (w : S) (a : MixedTrace.cycles (ω.comp (A.loc w)) (O w)) :
    T.inv w a = U.inv w a := by
  rw [← T.base_value inj,← U.base_value inj]
  apply h.unique (T.base_descends inj) (U.base_descends inj) _ (local_closed w a)
  rw [T.base_value,U.base_value,same]

include h inj in
theorem data_eq (same : T.inv v b = U.inv v b) : T = U := by
  have e : T.inv = U.inv := funext fun w => LinearMap.ext (h.inv_eq inj T U same w)
  cases T
  cases U
  congr

end Spans
end Selmer.ArithInv
#print axioms Selmer.ArithInv.Control.spans_at
#print axioms Selmer.ArithInv.Spans.unique
#print axioms Selmer.ArithInv.Spans.equiv
#print axioms Selmer.ArithInv.Spans.inv_eq
#print axioms Selmer.ArithInv.Spans.data_eq
