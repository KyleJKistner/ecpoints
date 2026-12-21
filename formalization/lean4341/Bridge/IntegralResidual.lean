import Bridge.IntegralWitness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod

/-!
# The residual dimension of an integral presentation

Every entry in the image matrix vanishes modulo the uniformizer.
Reduction of the cokernel by (π,p) therefore recovers the whole
coordinate space, even if the determinant vanishes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ECPoints.Global.Adic
open Selmer Normalize Duality Matrix Function
open scoped Pointwise Classical

variable {J : Type} [CommRing J] [StarRing J] {N p : ℕ} [Fact p.Prime]
  (C : Cyclo.Data J (ZMod p) N)
  {I : Type} [Fintype I] (Y : Matrix I I J) (hY : ∀ i j, C.π ∣ Y i j)
  {M : Type*} [AddCommGroup M] [Module J M]

abbrev tangent (M : Type*) [AddCommGroup M] [Module J M] :=
  Ideal.span ({C.π,(p : J)} : Set J) • (⊤ : Submodule J M)

theorem tangent_mem (x : M) : x ∈ tangent C M ↔ ∃ z : M, C.π • z = x := by
  have hp : C.π ∣ (p : J) := (C.kernel _).mp (by rw [map_natCast,ZMod.natCast_self])
  rw [tangent,Ideal.span_pair_eq_span_left_iff_dvd.mpr hp,Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp only [Submodule.mem_top,true_and]

include hY in
lemma residual_relation (v : I → J) :
    (mapVector C.ρ) (differential Y v) = 0 := by
  have he : Y.map C.ρ = 0 := Matrix.ext fun i j => (C.kernel _).mpr (hY i j)
  exact (funext (C.ρ.map_mulVec Y v)).trans (by rw [he,zero_mulVec])

include hY in
theorem residual_equiv (e : Coker Y ≃ₗ[J] M) :
    Nonempty ((M ⧸ tangent C M) ≃+ (I → ZMod p)) := by
  let q := (LinearMap.range (differential Y)).mkQ
  let t := (tangent C M).mkQ
  let f := (t.comp (e.toLinearMap.comp q)).toAddMonoidHom
  let g := (mapVector (ι := I) C.ρ).toAddMonoidHom
  have sf : Surjective f :=
    (tangent C M).mkQ_surjective.comp
      (e.surjective.comp (LinearMap.range (differential Y)).mkQ_surjective)
  have sg : Surjective g := by
    intro y
    choose x hx using fun i => C.surj (y i)
    exact ⟨x,funext hx⟩
  have ker : f.ker = g.ker := by
    ext v
    rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker]
    change (Submodule.Quotient.mk (p := tangent C M) (e (q v)) = 0) ↔ mapVector C.ρ v = 0
    rw [Submodule.Quotient.mk_eq_zero,tangent_mem]
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩ := e.surjective z
      obtain ⟨x,rfl⟩ := (LinearMap.range (differential Y)).mkQ_surjective w
      have ht : q (v - C.π • x) = 0 := by
        apply e.injective
        rw [map_sub,map_smul,map_sub,map_smul,hz,sub_self,map_zero]
      obtain ⟨a,ha⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range (differential Y))).mp ht
      have hs := residual_relation C Y hY a
      rw [ha,map_sub,map_smulₛₗ,C.pi_zero,zero_smul,sub_zero] at hs
      exact hs
    · intro hv
      choose z hz using fun i => (C.kernel (v i)).mp (congrFun hv i)
      have he : v = C.π • z := funext hz
      exact ⟨e (q z),by rw [he,map_smul,map_smul]⟩
  have ef := QuotientAddGroup.quotientKerEquivOfSurjective f sf
  exact ⟨(ef.symm.trans (QuotientAddGroup.quotientAddEquivOfEq ker)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective g sg)⟩

include hY in
theorem dimension [Module (ZMod p) (M ⧸ tangent C M)] (e : Coker Y ≃ₗ[J] M) :
    Module.finrank (ZMod p) (M ⧸ tangent C M) = Fintype.card I := by
  obtain ⟨a⟩ := residual_equiv C Y hY e
  let b := LinearEquiv.ofBijective (a.toAddMonoidHom.toZModLinearMap p) a.bijective
  exact b.finrank_eq.trans (Module.finrank_pi _)

end ECPoints.Global.Adic

#print axioms ECPoints.Global.Adic.dimension
