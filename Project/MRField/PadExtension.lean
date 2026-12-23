import OAI.NumberTheory.ShaAV.Descent.Bridge

/-!
# Choosing the local algebraic closure inside the ambient field
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace MRField.Ambient
open SAV SAV.Descent OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits
open scoped Classical
variable {k K : Type} [Field k] [NumberField k] [Algebra k ℂ]
  [Field K] [NumberField K] [Algebra k K]
  (i : AlgebraicClosure K →ₐ[k] ℂ) {r : Nat.Primes} (e : Pad r)

def inclusion : PadicAlgCl r.val →+* ℂ :=
  e.symm.toRingHom.comp (algebraMap _ _)

theorem inclusion_mem (x : PadicAlgCl r.val) : inclusion e x ∈ padAlg e := by
  apply mem_padAlg.mpr
  change IsAlgebraic ℚ_[r.val] (e (e.symm _))
  rw [e.apply_symm_apply]
  exact ((Algebra.IsIntegral.isIntegral (R := ℚ_[r.val]) x).map
    (IsScalarTower.toAlgHom ℚ_[r.val] (PadicAlgCl r.val) (Cp r))).isAlgebraic

theorem inclusion_onto {x : ℂ} (h : x ∈ padAlg e) : x ∈ (inclusion e).range := by
  obtain ⟨y,hy⟩ := exists_coe_padicAlgCl (mem_padAlg.mp h)
  exact ⟨y,(congrArg e.symm hy).trans (e.symm_apply_apply _)⟩

theorem extend_local {F : Type} [Field F] [Algebra k F] (b : F →ₐ[k] ℂ)
    (hb : image b ≤ padAlg e) :
    ∃ j : AlgebraicClosure F →ₐ[k] ℂ, base j = b ∧ image j ≤ padAlg e := by
  let f := inclusion e
  let q := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h),by
      rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩⟩
  let c := b.toRingHom.codRestrict f.range (fun x => inclusion_onto e (hb ⟨x,rfl⟩))
  let d := q.symm.toRingHom.comp c
  have hd (x : F) : f (d x) = b x :=
    congrArg Subtype.val (q.apply_symm_apply (c x))
  letI := d.toAlgebra
  let u : AlgebraicClosure F →ₐ[F] PadicAlgCl r.val := IsAlgClosed.lift
  let w := f.comp u.toRingHom
  have hw (x : F) : w (algebraMap F _ x) = b x := by
    change f (u _) = _
    rw [u.commutes]
    exact hd x
  let j : AlgebraicClosure F →ₐ[k] ℂ := { w with
    commutes' x := by
      rw [IsScalarTower.algebraMap_apply k F (AlgebraicClosure F)]
      exact (hw _).trans (b.commutes x) }
  exact ⟨j,AlgHom.ext hw,by rintro _ ⟨x,rfl⟩; exact inclusion_mem e (u x)⟩

end MRField.Ambient
#print axioms MRField.Ambient.extend_local
