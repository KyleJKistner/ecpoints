import Selmer.OldContinuousDescent

/-!
# Descent of prescribed global representatives

If inflation preserves the local conditions and cocycles descend, the
specified representatives of a basis in the larger diagram are already
a basis downstairs. This avoids asking for a second presentation of the
old diagram or a choice of its positive local cochains.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.Prime.Excision

open Function Module Filter
open Selmer Bar Boundary ContinuousFibre ResidualRows OldContinuous

variable {Γ Λ S T k V ι : Type*} [Group Γ] [Group Λ] [Field k] [AddCommGroup V] [Module k V]
    {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
    {B : Sites Λ T} {M : Λ → Filter Λ} {P : ∀ v, B.D v → Filter (B.D v)}
    {μ : Γ →* Module.End k V} {ν : Λ →* Module.End k V}
    {G : Diagram A μ N O} {J : Diagram B ν M P} {π : Λ →* Γ}
    (D : Descent G J π) (inflate : ∀ z : selmerCycles G, z.val ∘ π ∈ selmerCycles J)
    [Fintype ι] [DecidableEq ι] (b : Basis ι k (GlobalSelmer J))
    (y : (ι → k) →ₗ[k] (Γ → V))
    (reps : ∀ i, ∃ z : selmerCycles J, z.val = y (Pi.single i 1) ∘ π ∧ classOfGlobal J z = b i)

include D inflate b reps in
theorem basis_transfer : GlobalBasis G y := by
  choose z hz cl using reps
  let u := (Pi.basisFun k ι).constr k z
  have eq : (classOfGlobal J).comp u = b.equivFun.symm.toLinearMap := by
    apply (Pi.basisFun k ι).ext
    intro i
    rw [LinearMap.comp_apply,show u _ = z i from Basis.constr_basis _ _ _ _,cl,
      LinearEquiv.coe_coe,Pi.basisFun_apply,Basis.equivFun_symm_apply]
    simp [Pi.single_apply,ite_smul]
  have up (a : ι → k) (g : Λ) : (u a).val g = y a (π g) := by
    let l := (LinearMap.proj g).comp ((selmerCycles J).subtype.comp u)
    have h : l = (LinearMap.proj (π g)).comp y := by
      apply (Pi.basisFun k ι).ext
      intro i
      change (u ((Pi.basisFun k ι) i)).val g = y ((Pi.basisFun k ι) i) (π g)
      rw [show u _ = z i from Basis.constr_basis _ _ _ _,hz,Pi.basisFun_apply]
      rfl
    exact LinearMap.congr_fun h a
  have down (a : ι → k) : y a ∈ selmerCycles G := by
    obtain ⟨w,hw⟩ := D.descend (u a)
    have h : y a = w.val := by
      funext g
      obtain ⟨g,rfl⟩ := D.onto g
      exact ((hw g).trans (up a g)).symm
    rw [h]
    exact w.property
  let v := y.codRestrict (selmerCycles G) down
  let C := (classOfGlobal G).comp v
  have inj : Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro a ha
    obtain ⟨w,hw⟩ := (global_exact G (v a)).mp ha
    apply b.equivFun.symm.injective
    rw [map_zero,← LinearEquiv.coe_coe,← eq,LinearMap.comp_apply,global_exact]
    refine ⟨w,funext fun g => ?_⟩
    rw [up,d0,D.compatible]
    exact congrFun hw (π g)
  have sur : Surjective C := by
    intro a
    obtain ⟨x,rfl⟩ := (LinearMap.range (globalBoundary G)).mkQ_surjective a
    let x' : selmerCycles J := ⟨_,inflate x⟩
    obtain ⟨r,hr⟩ := b.equivFun.symm.surjective (classOfGlobal J x')
    have h : classOfGlobal J (u r - x') = 0 := by
      rw [map_sub,sub_eq_zero]
      exact (LinearMap.congr_fun eq r).trans hr
    obtain ⟨w,hw⟩ := (global_exact J _).mp h
    refine ⟨r,?_⟩
    change classOfGlobal G (v r) = classOfGlobal G x
    rw [← sub_eq_zero,← map_sub,global_exact]
    refine ⟨w,funext fun g => ?_⟩
    obtain ⟨g,rfl⟩ := D.onto g
    have he := congrFun hw g
    change ν g w - w = (u r).val g - x.val (π g) at he
    rwa [D.compatible,up] at he
  exact ⟨LinearEquiv.ofBijective C ⟨inj,sur⟩,fun a => ⟨v a,rfl,rfl⟩⟩

end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.basis_transfer
