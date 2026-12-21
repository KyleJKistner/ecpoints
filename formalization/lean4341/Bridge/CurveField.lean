import Bridge.CurveRecord

/-!
# Finite Galois fields for the continuous recording quotient

Start with the Krull topology on the absolute Galois group of the rationals.
The quotient homomorphism has open normal kernel, giving a finite Galois
extension in the chosen algebraic closure and exact absolute and relative
degrees. The auxiliary abelian data can be any locally constant homomorphism.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Curve.Record
open Selmer OAI.NumberTheory.RankCircuits.XL North Reef
open Filter Module IntermediateField
open scoped Topology

section General
variable {B : Type*} [Group B] (q : GQ →* B)

/-- The field cut out by a homomorphism. -/
def cut : IntermediateField ℚ QB := fixedField q.ker

def closedKernel (hq : IsLocallyConstant q) : ClosedSubgroup GQ :=
  ⟨q.ker,q.ker.isClosed_of_isOpen (hq.isOpen_fiber 1)⟩

theorem cut_fixing (hq : IsLocallyConstant q) :
    (cut q).fixingSubgroup = q.ker :=
  InfiniteGalois.fixingSubgroup_fixedField (closedKernel q hq)

theorem cut_galois (hq : IsLocallyConstant q) :
    FiniteDimensional ℚ (cut q) ∧ IsGalois ℚ (cut q) := by
  apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).mp
  rw [cut_fixing q hq]
  exact ⟨hq.isOpen_fiber 1, inferInstance⟩

/-- The concrete isomorphism from the image to the Galois group. -/
def cutAut (hq : IsLocallyConstant q) : q.range ≃* Gal((cut q)/ℚ) := by
  let U := closedKernel q hq
  let _ : U.toSubgroup.Normal := inferInstanceAs q.ker.Normal
  exact (QuotientGroup.quotientKerEquivRange q).symm.trans
    (InfiniteGalois.normalAutEquivQuotient U)

theorem cut_degree (hq : IsLocallyConstant q) : finrank ℚ (cut q) = Nat.card q.range := by
  obtain ⟨_,_⟩ := cut_galois q hq
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr (cutAut q hq).toEquiv).symm

variable {K L : IntermediateField ℚ QB}

/-- Relative degree using the actual inclusion of subfields in Q-bar. -/
def relativeFinrank (h : K ≤ L) : ℕ :=
  let _ := (inclusion h).toAlgebra
  finrank K L

theorem over_mul (h : K ≤ L) : finrank ℚ K * relativeFinrank h = finrank ℚ L := by
  let _ := (inclusion h).toAlgebra
  let _ : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq (fun a => ((inclusion h).commutes a).symm)
  exact Module.finrank_mul_finrank ℚ K L

end General

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A ι : Type*} [CommGroup A] (χ : GQ →* A) (z : ι → Cycle E p)

/-- The residual component is locally constant by continuity of the actual
OpenAI realization, without a hypothesis on the image. -/
theorem residual_lc : IsLocallyConstant (residual E p).asGroupHom := by
  have hm : IsLocallyConstant (Tate.rep E p).bar.rho :=
    (IsLocallyConstant.iff_continuous _).mpr (Tate.rep E p).bar.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hm g] with h he
  exact Units.ext (congrArg Matrix.toLin' he)

theorem joint_lc (hχ : IsLocallyConstant χ) : IsLocallyConstant (joint E p χ) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (residual_lc E p) g,
    (IsLocallyConstant.iff_eventually_eq _).mp hχ g] with h he ha
  exact Prod.ext he ha

variable [Fintype ι]

theorem recording_lc (hχ : IsLocallyConstant χ) : IsLocallyConstant (π E p χ z) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have hx : ∀ᶠ h in 𝓝 g, ∀ i, values E p z h i = values E p z g i :=
    eventually_all.mpr fun i => (z i).property.1 g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (joint_lc E p χ hχ) g, hx]
    with h he hv
  exact (eq_iff E p χ z h g).mpr ⟨he,funext hv⟩

/-- The finite Galois extension recording the cocycle data. -/
abbrev fieldOf := cut (π E p χ z)

theorem galois (hχ : IsLocallyConstant χ) :
    FiniteDimensional ℚ (fieldOf E p χ z) ∧ IsGalois ℚ (fieldOf E p χ z) :=
  cut_galois _ (recording_lc E p χ z hχ)

def galEquiv (hχ : IsLocallyConstant χ) :
    Q E p χ z ≃* Gal((fieldOf E p χ z)/ℚ) := by
  let q := π E p χ z
  let U := closedKernel q (recording_lc E p χ z hχ)
  let _ : U.toSubgroup.Normal := inferInstanceAs q.ker.Normal
  exact (QuotientGroup.quotientKerEquivOfSurjective q (onto E p χ z)).symm.trans
    (InfiniteGalois.normalAutEquivQuotient U)

theorem galEquiv_π (hχ : IsLocallyConstant χ) (g : GQ) :
    let _ := (galois E p χ z hχ).2
    galEquiv E p χ z hχ (π E p χ z g) = AlgEquiv.restrictNormalHom (fieldOf E p χ z) g := by
  let q := π E p χ z
  let e := QuotientGroup.quotientKerEquivOfSurjective q (onto E p χ z)
  let U := closedKernel q (recording_lc E p χ z hχ)
  let _ : U.toSubgroup.Normal := inferInstanceAs q.ker.Normal
  let f := InfiniteGalois.normalAutEquivQuotient U
  change f (e.symm (e (g : GQ ⧸ q.ker))) = f (g : GQ ⧸ q.ker)
  rw [MulEquiv.symm_apply_apply]

theorem field_degree (hχ : IsLocallyConstant χ) :
    finrank ℚ (fieldOf E p χ z) = Nat.card (Q E p χ z) := by
  obtain ⟨_,_⟩ := galois E p χ z hχ
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr (galEquiv E p χ z hχ).toEquiv).symm

omit [Fintype ι] in
theorem abelian_le (hχ : IsLocallyConstant χ) : cut χ ≤ fieldOf E p χ z := by
  apply (IntermediateField.le_iff_le (π E p χ z).ker _).mpr
  rw [cut_fixing χ hχ]
  intro g hg
  rw [MonoidHom.mem_ker,← abelian_π E p χ z, MonoidHom.mem_ker.mp hg, map_one]

omit [Fintype ι] in
theorem joint_le (hχ : IsLocallyConstant χ) : cut (joint E p χ) ≤ fieldOf E p χ z := by
  apply (IntermediateField.le_iff_le (π E p χ z).ker _).mpr
  rw [cut_fixing _ (joint_lc E p χ hχ)]
  intro g hg
  rw [MonoidHom.mem_ker]
  have h : (joint E p χ).rangeRestrict g = 1 := by
    rw [← base_π E p χ z, MonoidHom.mem_ker.mp hg, map_one]
  exact congrArg Subtype.val h

/-- The field is finite Galois over each of its intermediate fields. -/
theorem galois_over (hχ : IsLocallyConstant χ) {K : IntermediateField ℚ QB}
    (h : K ≤ fieldOf E p χ z) :
    let _ := (inclusion h).toAlgebra
    FiniteDimensional K (fieldOf E p χ z) ∧ IsGalois K (fieldOf E p χ z) := by
  obtain ⟨_,_⟩ := galois E p χ z hχ
  let _ := (inclusion h).toAlgebra
  let _ : IsScalarTower ℚ K (fieldOf E p χ z) :=
    IsScalarTower.of_algebraMap_eq (fun a => ((inclusion h).commutes a).symm)
  exact ⟨FiniteDimensional.right ℚ K _,IsGalois.tower_top_of_isGalois ℚ K _⟩

/-- The relative degree over the auxiliary abelian field agrees with the
order of the kernel of the abelian projection on the finite quotient. -/
theorem field_over_abelian (hχ : IsLocallyConstant χ) :
    relativeFinrank (abelian_le E p χ z hχ) = Nat.card (abelian E p χ z).ker := by
  let _ := (cut_galois χ hχ).1
  apply Nat.mul_left_cancel (finrank_pos (R := ℚ) (M := cut χ))
  rw [over_mul, field_degree E p χ z hχ, cut_degree χ hχ,
    ← (abelian E p χ z).ker.card_mul_index, Subgroup.index_ker, abelian_range, mul_comm]

theorem field_over_abelian_le (hχ : IsLocallyConstant χ) :
    relativeFinrank (abelian_le E p χ z hχ) ≤
      Nat.card (residual E p).asGroupHom.range * p.val ^ (2 * Fintype.card ι) := by
  rw [field_over_abelian E p χ z hχ]
  exact relative_degree_le E p χ z

variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z))

include hp hi hz in
theorem field_over_abelian_exact (hχ : IsLocallyConstant χ) :
    relativeFinrank (abelian_le E p χ z hχ) =
      Nat.card (restricted E p χ).range * p.val ^ (2 * Fintype.card ι) := by
  rw [field_over_abelian E p χ z hχ,relative_degree E p χ z hp hi hz]

include hp hi hz in
theorem field_over_joint (hχ : IsLocallyConstant χ) :
    relativeFinrank (joint_le E p χ z hχ) = p.val ^ (2 * Fintype.card ι) := by
  have hj := joint_lc E p χ hχ
  let _ := (cut_galois _ hj).1
  apply Nat.mul_left_cancel (finrank_pos (R := ℚ) (M := cut (joint E p χ)))
  rw [over_mul, field_degree E p χ z hχ, cut_degree _ hj, degree E p χ z hp hi hz]

include hp hi hz in
/-- A directly usable form for a continuous character to a discrete
abelian group. Its continuity gives the locally constant input automatically. -/
theorem continuous_field [TopologicalSpace A] [DiscreteTopology A] (hχ : Continuous χ) :
    NumberField (fieldOf E p χ z) ∧ IsGalois ℚ (fieldOf E p χ z) ∧
    finrank ℚ (fieldOf E p χ z) =
      Nat.card (joint E p χ).range * p.val ^ (2 * Fintype.card ι) := by
  have h := (IsLocallyConstant.iff_continuous _).mpr hχ
  obtain ⟨_,hg⟩ := galois E p χ z h
  exact ⟨NumberField.of_module_finite ℚ _, hg,
    (field_degree E p χ z h).trans (degree E p χ z hp hi hz)⟩

end ECPoints.Curve.Record

#print axioms ECPoints.Curve.Record.cut_degree
#print axioms ECPoints.Curve.Record.residual_lc
#print axioms ECPoints.Curve.Record.recording_lc
#print axioms ECPoints.Curve.Record.galois
#print axioms ECPoints.Curve.Record.galEquiv_π
#print axioms ECPoints.Curve.Record.galois_over
#print axioms ECPoints.Curve.Record.field_over_joint
#print axioms ECPoints.Curve.Record.field_over_abelian_exact
#print axioms ECPoints.Curve.Record.field_over_abelian_le
#print axioms ECPoints.Curve.Record.continuous_field
