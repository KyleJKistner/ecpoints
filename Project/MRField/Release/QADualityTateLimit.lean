import MRField.Release.QADualityPTate
import MRField.Release.QADualityLimit
import MRField.Release.ScoutDigits

/-!
# Coordinates of p-power towers by the actual period exact sequence

The integer representatives can be chosen independently at each level.
The exact kernel forces congruence. The limit is independent of every
choice and detects the original tower.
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

def Presents (x : Y) (z : ℕ → Λ) : Prop :=
  ∀ b, read ℓ A b (z b) = x.val b

theorem present (x : Y) : ∃ z, Presents ℓ x z := by
  have h (b : ℕ) : ∃ w, read ℓ A b w = x.val b :=
    (exact_right A (pow_pos ℓ.property.pos _) _).mp (PTate.killed x b)
  exact Classical.axiomOfChoice h

theorem congruent {x : Y} {z : ℕ → Λ} (h : Presents ℓ x z)
    (b i : ℕ) (le : b ≤ i) :
    ∃ w, z i - z b = (ℓ : ℕ)^b • w := by
  apply (exact_left A (pow_pos ℓ.property.pos _) _).mp
  change read ℓ A b (z i - z b) = 0
  rw [map_sub,h,sub_eq_zero]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [← MRScout.Digits.lower ℓ b j (z _),h]
  exact PTate.lower x b j

omit [DecidableEq n] [Fintype n] in
theorem converges {x : Y} {z : ℕ → Λ} (h : Presents ℓ x z) :
    ∃ y, Tendsto (fun i => digits ℓ e (z i)) atTop (𝓝 y) := by
  apply Scalars.limit_pi (p := ℓ.val) (fun i => e.symm (z i))
  intro b i le j
  obtain ⟨w,hw⟩ := congruent ℓ h b i le
  refine ⟨e.symm w j,?_⟩
  have u := congrArg (fun v : Λ => e.symm v j) hw
  simpa [nsmul_eq_mul] using u

omit [DecidableEq n] [Fintype n] in
theorem exists_coords (x : Y) : ∃ y, ∀ z, Presents ℓ x z →
    Tendsto (fun i => digits ℓ e (z i)) atTop (𝓝 y) := by
  obtain ⟨z,hz⟩ := present ℓ x
  obtain ⟨y,hy⟩ := converges ℓ e hz
  refine ⟨y,fun w hw => ?_⟩
  apply tendsto_pi_nhds.mpr
  intro j
  have hlim : Tendsto (fun i => digits ℓ e (w i) j - digits ℓ e (z i) j) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨m,hm⟩ := Scalars.nearby (p := ℓ.val) hε
    filter_upwards [eventually_ge_atTop m] with i hi
    rw [dist_zero_right]
    have he : read ℓ A i (w i - z i) = 0 := by rw [map_sub,hw,hz,sub_self]
    obtain ⟨v,hv⟩ := (exact_left A (pow_pos ℓ.property.pos i) _).mp he
    have eq := congrArg (fun u : Λ => e.symm u j) hv
    have dv : ((ℓ : ℕ) : ℤ)^i ∣ e.symm (w i) j - e.symm (z i) j :=
      ⟨e.symm v j,by simpa [nsmul_eq_mul] using eq⟩
    unfold digits
    rw [← Int.cast_sub]
    exact ((Padic.norm_int_le_pow_iff_dvd _ _).mpr ((pow_dvd_pow _ hi).trans dv)).trans_lt hm
  simpa using hlim.add (tendsto_pi_nhds.mp hy j)

def value (x : Y) := (exists_coords ℓ e x).choose

omit [DecidableEq n] [Fintype n] in
theorem tends {x : Y} {z : ℕ → Λ} (h : Presents ℓ x z) :
    Tendsto (fun i => digits ℓ e (z i)) atTop (𝓝 (value ℓ e x)) :=
  (exists_coords ℓ e x).choose_spec z h

def coord : Y →+ (n → R) :=
  AddMonoidHom.mk' (value ℓ e) (fun x y => by
    obtain ⟨z,hz⟩ := present ℓ x
    obtain ⟨w,hw⟩ := present ℓ y
    have h : Presents ℓ (x+y) (fun i => z i + w i) := by
      intro i
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hz i) (hw i))
    apply tendsto_nhds_unique (tends ℓ e h)
    convert (tends ℓ e hz).add (tends ℓ e hw) using 1
    funext i j
    simp [digits])

omit [DecidableEq n] in
theorem injective : Function.Injective (coord ℓ e) := by
  intro x y he
  obtain ⟨z,hz⟩ := present ℓ x
  obtain ⟨w,hw⟩ := present ℓ y
  apply PTate.ext
  intro b
  have t := tends ℓ e hz
  change value ℓ e x = value ℓ e y at he
  rw [he] at t
  obtain ⟨i,hi,heq⟩ := ((eventually_ge_atTop b).and
    (MRScout.Digits.eventual ℓ e z w t (tends ℓ e hw) b)).exists
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← PTate.lower x b j,← PTate.lower y b j,← hz,← hw,lower,lower]
  exact heq
end QADuality.Adic
#print axioms QADuality.Adic.converges
#print axioms QADuality.Adic.tends
#print axioms QADuality.Adic.coord
#print axioms QADuality.Adic.injective
