import MRField.Release.QADualityTateLimit

/-!
# A complete integral basis of the Tate module

The image of the coordinates from the period sequence is exactly
the vectors with integral coordinates. No choice of a Galois basis
is required in this step.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
namespace QADuality.Adic
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp Filter Topology
open Matrix Groups MumfordTate MRScout.Abelian MRScout.Fields MRScout.Digits MRScout.Periods
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (ℓ : Nat.Primes)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Λ" => MRScout.Digits.L A
local notation "Y" => PTate (ℓ : ℕ) P
local notation "R" => ℚ_[ℓ]
variable (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "Z" => ℤ_[ℓ]

def periodTower (v : Λ) : Y :=
  ⟨fun b => read ℓ A b v,by
    refine ⟨?_,fun b => ?_⟩
    · have h := (exact_right A (pow_pos ℓ.property.pos 0) (read ℓ A 0 v)).mpr ⟨v,rfl⟩
      simpa using h
    · simpa only [pow_one,Nat.one_add] using MRScout.Digits.lower ℓ b 1 v⟩

omit [DecidableEq n] [Fintype n] in
theorem coord_period (v : Λ) : coord ℓ e (periodTower ℓ v) = digits ℓ e v :=
  tendsto_nhds_unique (tends ℓ e (x := periodTower ℓ v) (z := fun _ => v) (fun _ => rfl))
    tendsto_const_nhds

omit [DecidableEq n] [Fintype n] in
theorem coord_scale (z : Z) (x : Y) :
    coord ℓ e (PTate.scale z x) = (z : R) • coord ℓ e x := by
  obtain ⟨w,hw⟩ := present ℓ x
  have h : Presents ℓ (PTate.scale z x) (fun i => Scalars.repr z i • w i) := by
    intro i
    dsimp only
    rw [map_nsmul,hw,PTate.scale_apply]
  apply tendsto_nhds_unique (tends ℓ e h)
  apply tendsto_pi_nhds.mpr
  intro j
  have hh := (Scalars.limit_repr z).mul (tendsto_pi_nhds.mp (tends ℓ e hw) j)
  simpa [digits,nsmul_eq_mul,coord] using hh

omit [DecidableEq n] [Fintype n] in
theorem integral (x : Y) (j : n) : ‖coord ℓ e x j‖ ≤ 1 := by
  obtain ⟨w,hw⟩ := present ℓ x
  exact le_of_tendsto (tendsto_pi_nhds.mp (tends ℓ e hw) j).norm
    (Eventually.of_forall (fun _ => Padic.norm_int_le_one _))

omit [Fintype n] in
theorem coord_basis (j : n) :
    coord ℓ e (periodTower ℓ (e (Pi.single j 1))) = Pi.single j 1 := by
  rw [coord_period]
  funext i
  simp [digits,Pi.single_apply]

def synthesize (z : n → Z) : Y :=
  ∑ j, PTate.scale (z j) (periodTower ℓ (e (Pi.single j 1)))

theorem coord_synthesize (z : n → Z) :
    coord ℓ e (synthesize ℓ e z) = fun j => (z j : R) := by
  rw [synthesize,map_sum]
  simp only [coord_scale,coord_basis]
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem synthesize_surjective : Function.Surjective (synthesize ℓ e) := by
  intro x
  let z : n → Z := fun j => ⟨_,integral ℓ e x j⟩
  exact ⟨z,injective ℓ e (coord_synthesize ℓ e z)⟩

theorem by_periods (T : P →+ P) (B : Module.End R (n → R))
    (h : ∀ v, coord ℓ e (PTate.map T (periodTower ℓ v)) = B (digits ℓ e v))
    (x : Y) :
    coord ℓ e (PTate.map T x) = B (coord ℓ e x) := by
  have comm (c : Z) (y : Y) : PTate.map T (PTate.scale c y) = PTate.scale c (PTate.map T y) :=
    PTate.ext fun b => map_nsmul T (Scalars.repr c b) (y.val b)
  obtain ⟨z,rfl⟩ := synthesize_surjective ℓ e x
  unfold synthesize
  rw [map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [comm,coord_scale,h,coord_scale,coord_period,map_smul]

end QADuality.Adic
#print axioms QADuality.Adic.coord_scale
#print axioms QADuality.Adic.integral
#print axioms QADuality.Adic.coord_synthesize
#print axioms QADuality.Adic.synthesize_surjective
#print axioms QADuality.Adic.by_periods
