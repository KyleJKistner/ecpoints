import Selmer.GeoDivision
import Selmer.GeoGenerators
import Selmer.GeoPivot

/-!
# Lifting a basis of the first geometric kernel

Any additive identification with a finite power of the residue field
lifts to coordinates over the complete coefficient ring. Action of the
residue field is recovered from its integer representatives. The argument
only uses geometric separation and the coordinate kernel formula.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open KummerControl

variable {G A R T k I : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [Field k] [Fintype I] [DecidableEq I]
  {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G}

theorem Uniformizer.separated (U : Uniformizer π)
    (ρ : R →+* k) (kill : ρ π = 0) (x : R)
    (h : ∀ n : ℕ, ∃ y, x = π ^ n * y) : x = 0 := by
  by_contra ne
  obtain ⟨n,u,rfl⟩ := U.factor x ne
  obtain ⟨y,hy⟩ := h (n+1)
  rw [pow_succ,mul_assoc] at hy
  have hu : (u : R) = π * y := power_injective U.regular n hy
  have he := congrArg ρ (Units.mul_inv u)
  rw [hu,map_mul,map_mul,kill,zero_mul,zero_mul,map_one] at he
  exact zero_ne_one he

namespace Tower

variable (W : Tower π L N M) (digits : Digits π)
  (ρ : R →+* k) (onto : Function.Surjective ρ)
  (ker : ∀ r, ρ r = 0 ↔ π ∣ r)
  (e : (I → k) ≃+ W.φ.ker)

include digits ker in
omit [Fintype I] in
theorem column (i : I) (v : T) (hv : W.t 1 v = (e (Pi.single i 1)).val) (r : R) :
    W.t 1 (r • v) = (e (Pi.single i (ρ r))).val := by
  obtain ⟨z,s,rfl⟩ := digits r
  have t : W.t 1 ((π * s) • v) = 0 :=
    (W.kernel _ _).mpr ⟨s • v,by rw [pow_one,mul_smul]⟩
  have he : Pi.single i ((z : ℤ) : k) = z • (Pi.single i 1 : I → k) := by
    rw [← Pi.single_smul']; simp
  rw [add_smul,map_add,t,add_zero,Int.cast_smul_eq_zsmul,map_zsmul,hv,
    map_add,map_mul,(ker π).mpr (dvd_refl _),zero_mul,add_zero,map_intCast,he,map_zsmul]
  rfl

include digits ker in
theorem lift_columns :
    ∃ f : (I → R) →ₗ[R] T, ∀ x, W.t 1 (f x) = (e (ρ ∘ x)).val := by
  choose v hv using fun i => W.onto_torsion 1 (e (Pi.single i 1)).val
    (by rw [pow_one]; exact (e (Pi.single i 1)).property)
  refine ⟨Fintype.linearCombination R v,fun x => ?_⟩
  rw [Fintype.linearCombination_apply,map_sum,
    show ρ ∘ x = ∑ i, Pi.single i (ρ (x i)) from (Finset.univ_sum_single (ρ ∘ x)).symm,
    map_sum]
  change _ = W.φ.ker.subtype (∑ i, e (Pi.single i (ρ (x i))))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => W.column digits ρ ker e i _ (hv i) _

include digits ker onto in
theorem lift_basis (compat : W.Compatible) (U : Uniformizer π) (complete : Complete π) :
    ∃ f : (I → R) ≃ₗ[R] T, ∀ x, W.t 1 (f x) = (e (ρ ∘ x)).val := by
  obtain ⟨f,hf⟩ := W.lift_columns digits ρ ker e
  have reg := W.regular compat
  have sep (x : T) (h : ∀ n : ℕ, ∃ v, x = π ^ n • v) : x = 0 :=
    W.separate x (fun n => (W.kernel n _).mpr (h n))
  have onto_f : Function.Surjective f := by
    apply generate complete sep f
    intro y
    let a : W.φ.ker := ⟨W.t 1 y,by simpa using W.killed 1 y⟩
    choose x hx using fun i => onto (e.symm a i)
    refine ⟨x,?_⟩
    have h : W.t 1 (y - f x) = 0 := by
      rw [map_sub,hf,show ρ ∘ x = e.symm a from funext hx,e.apply_symm_apply]
      exact sub_self _
    simpa using (W.kernel _ _).mp h
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have div (n : ℕ) (w : I → R) (hw : f w = 0) : ∃ v, w = π ^ n • v := by
      induction n generalizing w with
      | zero => exact ⟨w,by rw [pow_zero,one_smul]⟩
      | succ n ih =>
        have h : ρ ∘ w = 0 := by
          apply e.injective
          rw [map_zero]
          exact Subtype.ext ((hf w).symm.trans (by rw [hw,map_zero]; rfl))
        choose y hy using fun i => (ker _).mp (congrFun h i)
        have he : w = π • y := funext hy
        rw [he,map_smul] at hw
        obtain ⟨v,hv⟩ := ih y (reg (hw.trans (smul_zero π).symm))
        exact ⟨v,by rw [he,hv,pow_succ',mul_smul]⟩
    funext i
    apply U.separated ρ ((ker _).mpr (dvd_refl _))
    intro n
    obtain ⟨v,hv⟩ := div n x hx
    exact ⟨v i,congrFun hv i⟩
  exact ⟨LinearEquiv.ofBijective f ⟨inj,onto_f⟩,hf⟩

end Tower
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Tower.lift_columns
#print axioms Selmer.KummerPreimage.Tower.lift_basis
