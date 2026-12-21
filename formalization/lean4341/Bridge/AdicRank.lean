import Bridge.CharacterGeneration
import Bridge.IntegralResidual
import Bridge.Scalars

/-!
# A p-adic rank bound from the residual dimension

Lift a basis of the quotient modulo π. The first φ(N) powers of π
times the lifts generate modulo p, hence over the p-adic integers.
Only integer scalars have to agree for the two module structures.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
namespace ECPoints.Global.Adic
open Function Module Selmer Selmer.KummerPreimage Selmer.Duality
open ECPoints.PrimePowerSwitch
open scoped Classical Pointwise

variable {J : Type} [CommRing J] [StarRing J] {N p : ℕ} [hp : Fact p.Prime]
  (C : Cyclo.Data J (ZMod p) N)
  {M : Type} [AddCommGroup M] [Module J M]

theorem tangent_eq : tangent C M = LinearMap.range (LinearMap.lsmul J M (C.π ^ 1)) := by
  ext x
  rw [tangent_mem,pow_one]
  rfl

theorem finite_tangent (fin : Finite (ModScalar M (C.π ^ 1))) : Finite (M ⧸ tangent C M) := by
  rw [tangent_eq]
  exact fin

variable [Module (ZMod p) (M ⧸ tangent C M)] {I : Type} [Fintype I]

theorem digits_at_basis (b : Basis I (ZMod p) (M ⧸ tangent C M)) (v : I → M)
    (hv : ∀ i, (tangent C M).mkQ (v i) = b i) (x : M) :
    ∃ (u : I → ℤ) (y : M), x = (∑ i, u i • v i) + C.π • y := by
  let q := (tangent C M).mkQ
  choose u hu using fun i => ZMod.intCast_surjective (b.repr (q x) i)
  have h : q (x - ∑ i, u i • v i) = 0 := by
    rw [map_sub,map_sum]
    have eq (i) : q (u i • v i) = (b.repr (q x) i) • b i := by
      rw [map_zsmul,show q (v i) = b i from hv i,← hu i,Int.cast_smul_eq_zsmul]
    simp_rw [eq]
    rw [b.sum_repr,sub_self]
  obtain ⟨y,hy⟩ := (tangent_mem C _).mp ((Submodule.Quotient.mk_eq_zero _).mp h)
  exact ⟨u,y,(sub_eq_iff_eq_add'.mp hy.symm)⟩

variable [Module ℤ_[p] M]

omit [Module (ZMod p) (M ⧸ tangent C M)] in
theorem successive_lifts (e : ℕ) (v : I → M)
    (step : ∀ x : M, ∃ (u : I → ℤ) (y : M), x = (∑ i, u i • v i) + C.π • y)
    (U : Submodule ℤ_[p] M)
    (gen : ∀ (j : Fin e) i, C.π ^ j.val • v i ∈ U)
    (x : M) {k : ℕ} (h : k ≤ e) : ∃ y : M, x - C.π ^ k • y ∈ U := by
  induction k with
  | zero => exact ⟨x, by rw [pow_zero,one_smul,sub_self]; exact U.zero_mem⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih (Nat.le_of_succ_le h)
    obtain ⟨u,y,hy⟩ := step z
    have mem : C.π ^ k • (∑ i, u i • v i) ∈ U := by
      rw [Finset.smul_sum]
      refine U.sum_mem (fun i _ => ?_)
      rw [smul_comm]
      exact U.toAddSubgroup.zsmul_mem (gen ⟨k,h⟩ i) (u i)
    refine ⟨y,?_⟩
    rw [hy,smul_add,← mul_smul,← pow_succ] at hz
    have t := U.add_mem hz mem
    convert t using 1
    abel

theorem padic_lifts (b : Basis I (ZMod p) (M ⧸ tangent C M))
    (sep : Separates (p : ℤ_[p]) M) (e : ℕ) (ram : (p : J) ∣ C.π ^ e) :
    ∃ f : (Fin e × I → ℤ_[p]) →ₗ[ℤ_[p]] M, Surjective f := by
  choose v hv using fun i => (tangent C M).mkQ_surjective (b i)
  let w : Fin e × I → M := fun r => C.π ^ r.1.val • v r.2
  let B := Pi.basisFun ℤ_[p] (Fin e × I)
  let f := B.constr ℤ_[p] w
  have gen (j : Fin e) (i : I) : C.π ^ j.val • v i ∈ LinearMap.range f :=
    ⟨B (j,i),B.constr_basis ℤ_[p] w (j,i)⟩
  refine ⟨f,generate (Bridge.complete p)
    (fun x hx => sep x fun k => (reduce_zero _ _ k).mpr (hx k)) f ?_⟩
  intro x
  obtain ⟨y,t,ht⟩ := successive_lifts C e v (digits_at_basis C b v hv)
    (LinearMap.range f) gen x (le_refl e)
  obtain ⟨a,ha⟩ := ram
  refine ⟨t,a • y,?_⟩
  rw [ht,ha,mul_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
  abel

theorem padic_rank [Module.Finite (ZMod p) (M ⧸ tangent C M)]
    (sep : Separates (p : ℤ_[p]) M) (e : ℕ) (ram : (p : J) ∣ C.π ^ e) :
    Module.finrank ℤ_[p] M ≤ e * Module.finrank (ZMod p) (M ⧸ tangent C M) := by
  obtain ⟨f,sur⟩ := padic_lifts C (Module.finBasis (ZMod p) _) sep e ram
  simpa only [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_surjective sur

end ECPoints.Global.Adic

#print axioms ECPoints.Global.Adic.padic_rank
