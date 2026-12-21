import Selmer.ArithInvBoundary

/-!
# A free cyclic summand in the top compact quotient

Each successive division removes one power of the uniformizer both
from a putative relation on the chosen table and from its boundary
representative. The residual trace rules out the final relation.
Self-injectivity then extends the normalized functional without
requiring any integral reciprocity or integral local invariant.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre RawFibre Bar ScalarRealization
open ScalarRealization.Compact ResidualRows Subcomplex

variable {Γ S R k : Type*} [CommRing R] [Field k] [Group Γ]
  {θ : R →+* k} {t : R} {ω : Γ →* R} {χ : Γ →* k}
  {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}
  {H : Conditions χ N} {K : ∀ v, Conditions (χ.comp (A.loc v)) (O v)}

theorem top_smul (r : R) (z : A.Top R) :
    top A θ (r • z) = θ r • top A θ z := by
  refine Prod.ext ?_ ?_
  · funext g h i; exact map_mul θ _ _
  · funext v g h; exact map_mul θ _ _

theorem top_cancel (D : Step θ t) {q : R} (nz : q ≠ 0)
    {x y : A.Top R} (h : q • x = q • y) : top A θ x = top A θ y := by
  refine Prod.ext ?_ ?_
  · funext g l i
    exact D.cancel nz (congrArg (fun z : A.Top R => z.1 g l i) h)
  · funext v g l
    exact D.cancel nz (congrArg (fun z : A.Top R => z.2 v g l) h)

namespace Control
variable (C : Control (A := A) θ ω H K) (D : Step θ t)
  {σ : A.Top k →ₗ[k] k} (kill : Descends A χ σ N O)

include C kill in
theorem kills_reduction (x : A.Top R) (hx : x ∈ B A ω N O) :
    σ (top A θ x) = 0 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  rw [C.reduce_boundary]
  exact kill _ _ (lc₂_map θ ha) (fun v g => (hb v g).mono fun _ h => congrArg θ h)

include C D kill in
theorem free (z : A.Top R) (nz : σ (top A θ z) ≠ 0)
    (r : R) (h : r • z ∈ B A ω N O) : r = 0 := by
  have step (n : ℕ) (q : R) (nil : q * t^n = 0) (a : R) (x : A.Top R)
      (hx : x ∈ B A ω N O) (eq : q • x = q • (a • z)) : q * a = 0 := by
    induction n generalizing q a x with
    | zero =>
      rw [pow_zero,mul_one] at nil
      rw [nil,zero_mul]
    | succ n ih =>
      by_cases zero : q = 0
      · rw [zero,zero_mul]
      have e := top_cancel D zero eq
      rw [top_smul] at e
      have hσ := C.kills_reduction kill x hx
      rw [e,map_smul,smul_eq_mul] at hσ
      have ha := (mul_eq_zero.mp hσ).resolve_right nz
      obtain ⟨b,hb⟩ := D.ker a ha
      rw [ha,zero_smul] at e
      obtain ⟨y,hy,ey⟩ := C.divide_boundary D _ hx e
      rw [hb,← mul_assoc]
      rw [pow_succ',← mul_assoc] at nil
      apply ih _ nil b y hy
      rw [ey,hb,← mul_smul q t y,mul_smul t b z,← mul_smul q t (b • z)] at eq
      exact eq
  obtain ⟨n,hn⟩ := D.nil
  simpa only [one_mul] using step n 1 (by rw [one_mul,hn]) r _ h rfl

include C D kill in
theorem normalized (inj : MixedTrace.SelfInjective R) (z : A.Top R)
    (nz : σ (top A θ z) ≠ 0) :
    ∃ tr : A.Top R →ₗ[R] R, Descends A ω tr N O ∧ tr z = 1 := by
  let P := B A ω N O
  let m := LinearMap.toSpanSingleton R _ (P.mkQ z)
  obtain ⟨f,hf⟩ := inj.factor m (LinearMap.id : R →ₗ[R] R) (by
    intro a ha
    apply C.free D kill z nz a
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change P.mkQ (a • z) = 0
    rw [map_smul]
    exact ha)
  refine ⟨f ∘ₗ P.mkQ,?_,?_⟩
  · intro a b ha hb
    have h : P.mkQ (RawFibre.cob A ω a b) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,b,ha,hb,rfl⟩
    rw [LinearMap.comp_apply,h,map_zero]
  · have h : f ((1 : R) • P.mkQ z) = 1 := hf 1
    rwa [one_smul] at h

end Control
end Selmer.ArithInv
#print axioms Selmer.ArithInv.Control.free
#print axioms Selmer.ArithInv.Control.normalized
