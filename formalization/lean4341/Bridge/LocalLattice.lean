module

public import OAI.NumberTheory.Transcendence.Arith.LocalCoh.Kummer
import OAI.NumberTheory.Transcendence.Arith.CFT.LocalIndex
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
import Mathlib.FieldTheory.Galois.NormalBasis

/-!
# Equivariant local multiplicative lattice

For an open normal subgroup of the absolute Galois group of the p-adic
field, the multiplicative group of its fixed field contains the direct
sum of a trivial copy of the integers and a regular integral p-adic
lattice with finite index. The finite quotient need not be cyclic.

The normal basis and neighbourhood arguments adapt the proofs of
`CFT.nonarch_index` and `exists_small_padic_lattice` in openai/math
at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache License 2.0.
The proof works directly over the fixed field, using the local p-adic
exponential, and transports the action through the Galois quotient.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints.Local.Lattice
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
open Function Filter IntermediateField
open scoped Topology

variable {p : ℕ} [Fact p.Prime]


section Quotient
variable (N : Subgroup (GQp p)) [N.Normal] (hN : IsOpen (N : Set (GQp p)))

/-- The quotient acts by the actual restrictions of the p-adic Galois action. -/
def galEquiv : GQp p ⧸ N ≃* Gal((fixedField N)/ℚ_[p]) :=
  InfiniteGalois.normalAutEquivQuotient ⟨N,N.isClosed_of_isOpen hN⟩

/-- The induced action on the multiplicative group in additive notation. -/
def unitHom : (GQp p ⧸ N) →* Multiplicative (AddAut (Additive (fixedField N)ˣ)) :=
  MonoidHom.mk' (fun h => Multiplicative.ofAdd (MulEquiv.toAdditive
    (Units.mapEquiv (galEquiv N hN h).toMulEquiv))) fun g h => by
      rw [map_mul]
      rfl

/-- Action at a single element, removing the multiplicative type tag. -/
def unitAction (h : GQp p ⧸ N) : AddAut (Additive (fixedField N)ˣ) :=
  (unitHom N hN h).toAdd

theorem unitAction_apply (g : GQp p ⧸ N) (x : Additive (fixedField N)ˣ) :
    (unitAction N hN g x).toMul.val = galEquiv N hN g x.toMul.val := rfl

@[simp] theorem unitAction_one (x : Additive (fixedField N)ˣ) :
    unitAction N hN 1 x = x := by
  rw [unitAction, map_one]
  rfl

theorem unitAction_mul (g h : GQp p ⧸ N) (x : Additive (fixedField N)ˣ) :
    unitAction N hN (g*h) x = unitAction N hN g (unitAction N hN h x) := by
  rw [unitAction, map_mul]
  rfl

theorem unitAction_mk (g : GQp p) (x : Additive (fixedField N)ˣ) :
    ((unitAction N hN (QuotientGroup.mk g) x).toMul.val : Qpbar p) =
      g x.toMul.val :=
  AlgEquiv.restrictNormalHom_apply (fixedField N) g x.toMul.val

omit [N.Normal] in
include hN in
theorem finite_extension : FiniteDimensional ℚ_[p] (fixedField N) := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  have h : (fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N,N.isClosed_of_isOpen hN⟩
  rw [h]
  exact hN

end Quotient


section Finite
variable {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L] [IsGalois ℚ_[p] L]
  {H : Type} [Group H] (u : H ≃* Gal(L/ℚ_[p]))

/-- An arbitrarily small normal-basis lattice. Scaling the entire basis by
one base-field element preserves the regular action. -/
theorem small_lattice {r : ℝ} (hr : 0 < r) :
    ∃ i : (H → ℤ_[p]) →+ L, Injective i ∧ (∀ x, ‖i x‖ < r) ∧
      Set.range i ∈ 𝓝 0 ∧ ∀ g x, u g (i x) = i (fun t => x (g⁻¹*t)) := by
  classical
  let : Fintype H := Fintype.ofEquiv _ u.symm.toEquiv
  let b := (IsGalois.normalBasis ℚ_[p] L).reindex u.symm.toEquiv
  let e := b.equivFun.symm.toContinuousLinearEquiv
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (e.continuous.continuousAt (x := 0)
    (by rw [map_zero]; exact Metric.ball_mem_nhds _ hr))
  obtain ⟨c,c0,cε⟩ := NormedField.exists_norm_lt ℚ_[p] hε
  have cn := norm_pos_iff.mp c0
  let coe (x : H → ℤ_[p]) := fun j => (x j : ℚ_[p])
  let i := AddMonoidHom.mk' (fun x => e (c • coe x)) fun x y => by
    have : coe (x + y) = coe x + coe y := by ext; simp [coe]
    rw [this, smul_add, map_add]
  refine ⟨i, fun x y he => ?_, fun x => ?_, ?_, ?_⟩
  · have : coe x = coe y := smul_right_injective _ cn (e.injective he)
    exact funext fun j => Subtype.ext (congrFun this j)
  · have hx : ‖coe x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (x j).property
    have hx' : ‖c‖ * ‖coe x‖ < ε := (mul_le_of_le_one_right c0.le hx).trans_lt cε
    exact mem_ball_zero_iff.mp (h (show c • coe x ∈ _ by simpa [norm_smul] using hx'))
  · have ht : Tendsto (fun x => c⁻¹ • e.symm x) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using (continuous_const_smul c⁻¹ |>.comp e.symm.continuous).tendsto 0
    refine mem_of_superset (ht (Metric.closedBall_mem_nhds _ zero_lt_one)) ?_
    intro y hy
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg zero_le_one] at hy
    refine ⟨fun j => ⟨_,hy j⟩, ?_⟩
    change e (c • c⁻¹ • e.symm y) = y
    rw [smul_inv_smul₀ cn, ContinuousLinearEquiv.apply_symm_apply]
  · intro g x
    have m (a) : u g (b a) = b (g*a) := by
      unfold b
      rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
      change u g ((IsGalois.normalBasis ℚ_[p] L) (u a)) =
        (IsGalois.normalBasis ℚ_[p] L) (u (g*a))
      rw [IsGalois.normalBasis_apply (u a), IsGalois.normalBasis_apply (u (g*a)), map_mul]
      rfl
    change u g (b.equivFun.symm (c • coe x)) =
      b.equivFun.symm (c • coe (fun t => x (g⁻¹*t)))
    rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a ↦ by simp [coe, m])

open PadicComplex

/-- The p-adic exponential carries the small lattice isomorphically onto
an open subgroup of the norm-one elements. This also works at p = 2. -/
theorem exponential_lattice :
    ∃ j : (H → ℤ_[p]) →+ Additive Lˣ, Injective j ∧
      Set.range j ∈ 𝓝 0 ∧ (∀ x, ‖(j x).toMul.val‖ = 1) ∧
      ∀ g x, u g (j x).toMul.val = (j (fun t => x (g⁻¹*t))).toMul.val := by
  have : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have : CharZero L := Local.charZero p L
  obtain ⟨log,hlog⟩ := exists_log (K := L) p
  obtain ⟨i,hi,hs,ho,he⟩ := small_lattice u (expRadius_pos p)
  have hn x : ‖NormedSpace.exp (i x)‖ = 1 :=
    LogTheory.close_norm ((LogTheory.norm_exp_sub_one (hs x)).trans_lt
      ((hs x).trans (expRadius_lt_one p)))
  let j := AddMonoidHom.mk' (fun x => Additive.ofMul
    (Units.mk0 (NormedSpace.exp (i x)) (norm_pos_iff.mp (by rw [hn x]; exact zero_lt_one))))
    fun x y => by
      apply Additive.toMul.injective
      apply Units.ext
      change NormedSpace.exp (i (x+y)) = NormedSpace.exp (i x) * NormedSpace.exp (i y)
      rw [map_add, LogTheory.exp_add (hs x) (hs y)]
  refine ⟨j, ?_, ?_, hn, ?_⟩
  · intro x y hxy
    have h : log (NormedSpace.exp (i x)) = log (NormedSpace.exp (i y)) :=
      congrArg (fun z : Additive Lˣ => log z.toMul.val) hxy
    rw [LogTheory.log_exp hlog (hs x), LogTheory.log_exp hlog (hs y)] at h
    exact hi h
  · obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp ho
    have ht : Tendsto Units.val (𝓝 (1:Lˣ)) (𝓝 (1:L)) := Units.continuous_val.tendsto _
    change ∀ᶠ z in 𝓝 (1:Lˣ), ∃ x, j x = Additive.ofMul z
    filter_upwards [ht (Metric.ball_mem_nhds _ (lt_min (expRadius_pos p) hε))] with z hz
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, lt_min_iff] at hz
    obtain ⟨x,hx⟩ := h (show log z.val ∈ Metric.ball 0 ε by
      rw [mem_ball_zero_iff, LogTheory.norm_log hlog hz.1]
      exact hz.2)
    refine ⟨x, Additive.toMul.injective (Units.ext ?_)⟩
    change NormedSpace.exp (i x) = z.val
    rw [hx, LogTheory.exp_log hlog hz.1]
  · intro g x
    change u g (NormedSpace.exp (i x)) = NormedSpace.exp (i (fun t => x (g⁻¹*t)))
    rw [← he]
    exact NormedSpace.map_exp_of_mem_ball (u g)
      (Local.isometry_algHom (u g).toAlgHom).continuous _ (LogTheory.mem_exp_ball (hs x))

end Finite

section Quotient
variable (N : Subgroup (GQp p)) [N.Normal] (hN : IsOpen (N : Set (GQp p)))

/-- A regular ℤₚ-lattice together with a trivial ℤ-summand embeds
equivariantly with finite index in the multiplicative group of the fixed field.
The quotient group is arbitrary, and its order may be divisible by p. -/
theorem exists_lattice :
    ∃ f : (ℤ × ((GQp p ⧸ N) → ℤ_[p])) →+ Additive (fixedField N)ˣ,
      Injective f ∧ f.range.FiniteIndex ∧
      ∀ h x, unitAction N hN h (f x) = f (x.1, fun t => x.2 (h⁻¹*t)) := by
  have := finite_extension N hN
  obtain ⟨j,hi,ho,hn,he⟩ := exponential_lattice (galEquiv N hN)
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm ℚ_[p]
  let P : (fixedField N)ˣ := Units.mk0 (algebraMap ℚ_[p] (fixedField N) a)
    ((map_ne_zero _).mpr (norm_pos_iff.mp (zero_lt_one.trans ha)))
  have hp : 1 < ‖P.val‖ := by simpa [P] using ha
  let f := AddMonoidHom.mk' (fun x : ℤ × ((GQp p ⧸ N) → ℤ_[p]) =>
    x.1 • Additive.ofMul P + j x.2) fun x y => by
      rw [Prod.fst_add, Prod.snd_add, add_zsmul, map_add, add_add_add_comm]
  refine ⟨f, ?_, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero f).mpr ?_
    rintro ⟨n,x⟩ e
    change P ^ n * (j x).toMul = 1 at e
    have hz : n = 0 := by
      apply (zpow_right_strictMono₀ hp).injective
      simpa [norm_mul, hn] using congrArg (fun y : (fixedField N)ˣ => ‖y.val‖) e
    refine Prod.ext hz (hi ?_)
    change j x = j 0
    rw [map_zero]
    apply Additive.toMul.injective
    simpa [hz] using e
  · let U : Subgroup (fixedField N)ˣ := AddSubgroup.toSubgroup f.range
    have hP : P ∈ U := by
      change Additive.ofMul P ∈ f.range
      exact ⟨(1,0), by simp [f]⟩
    have hU : IsOpen (U : Set (fixedField N)ˣ) := by
      apply U.isOpen_of_mem_nhds (g := 1)
      change (f.range : Set (Additive (fixedField N)ˣ)) ∈ 𝓝 0
      refine mem_of_superset ho ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨(0,x), by simp [f]⟩
    exact ⟨CFT.field_index_ne_zero U hU P hP hp⟩
  · rintro g ⟨n,x⟩
    have hfix : unitAction N hN g (Additive.ofMul P) = Additive.ofMul P :=
      Additive.toMul.injective (Units.ext ((galEquiv N hN g).commutes a))
    have hj : unitAction N hN g (j x) = j (fun t => x (g⁻¹*t)) :=
      Additive.toMul.injective (Units.ext (he g x))
    change unitAction N hN g (n • Additive.ofMul P + j x) =
      n • Additive.ofMul P + j (fun t => x (g⁻¹*t))
    rw [map_add, map_zsmul, hfix, hj]

end Quotient

end ECPoints.Local.Lattice
