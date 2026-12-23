import MRChecks.Power
import MRField.Release.QADualityPiece
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs

/-! # One digit of orbit generation suffices for a uniform finite depth

The coefficient ring may be a global order. Everything is tested modulo an
extra digit. Neither localness of the ring nor finite generation of the
ambient module over that ring is needed.
-/
noncomputable section
set_option autoImplicit false
namespace MRScout.OrbitDepth
open MRChecks.Power Filter Submodule
variable {R M G : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (π : R) (ρ : G → Module.End R M)

def fills (x : M) (n : ℕ) : Prop :=
  multiples π n M ≤ span R (Set.range fun g => ρ g x) ⊔ multiples π (n+1) M

/-- A representation of each required digit can be multiplied by π. -/
theorem advance {x : M} {n : ℕ} (h : fills π ρ x n) : fills π ρ x (n+1) := by
  rintro _ ⟨v,rfl⟩
  obtain ⟨y,hy,_,⟨z,rfl⟩,e⟩ := Submodule.mem_sup.mp
    (h (show π^n • v ∈ multiples π n M from ⟨v,rfl⟩))
  refine Submodule.mem_sup.mpr ⟨π • y,Submodule.smul_mem _ π hy,
    π^(n+1+1) • z,⟨z,rfl⟩,?_⟩
  rw [pow_succ' π (n+1),mul_smul,← smul_add,e,pow_succ' π n,mul_smul]

theorem increase {x : M} {n t : ℕ} (h : fills π ρ x n) (le : n ≤ t) :
    fills π ρ x t := by
  induction le with
  | refl => exact h
  | step _ ih => exact advance π ρ ih

/-- Generation at depth n depends only on the orbit seed modulo π^(n+1). -/
theorem near {x y : M} {n : ℕ} (h : fills π ρ x n)
    (close : y - x ∈ multiples π (n+1) M) : fills π ρ y n := by
  apply le_trans h
  refine sup_le (span_le.mpr ?_) le_sup_right
  rintro _ ⟨g,rfl⟩
  have hg : ρ g y ∈ span R (Set.range fun a => ρ a y) :=
    subset_span ⟨g,rfl⟩
  have diff : ρ g y - ρ g x ∈ multiples π (n+1) M := by
    obtain ⟨z,hz⟩ := close
    exact ⟨ρ g z,by rw [← map_sub,hz,map_smul]⟩
  refine Submodule.mem_sup.mpr ⟨_,hg,_,(multiples π (n+1) M).neg_mem diff,?_⟩
  rw [← sub_eq_add_neg,sub_sub_cancel]

def clusters (π : R) (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ a : ℕ → M, ∃ x : M, ∀ n, ∃ᶠ i in atTop, a i - x ∈ multiples π n M

/-- A fixed depth for the whole complement of a smaller lattice. -/
theorem uniform (compact : clusters π M)
    (point : ∀ x : M, x ≠ 0 → ∃ n, fills π ρ x n) (u : ℕ) :
    ∃ n : ℕ, ∀ x ∉ multiples π u M, fills π ρ x n := by
  classical
  by_contra! bad
  choose a ha fail using bad
  obtain ⟨x,hx⟩ := compact a
  have nz : x ≠ 0 := by
    rintro rfl
    obtain ⟨i,hi⟩ := (hx u).exists
    exact ha i (by simpa using hi)
  obtain ⟨n,hn⟩ := point x nz
  obtain ⟨i,hi,large⟩ := ((hx (n+1)).and_eventually (eventually_ge_atTop n)).exists
  exact fail i (increase π ρ (near π ρ hn hi) large)

end MRScout.OrbitDepth
#print axioms MRScout.OrbitDepth.advance
#print axioms MRScout.OrbitDepth.increase
#print axioms MRScout.OrbitDepth.near
#print axioms MRScout.OrbitDepth.uniform

/-! # Finite digits give a cluster point inside the same projected lattice -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7800
namespace MRScout.OrbitDepth
open MRField Orbit SAV QAInterp MRChecks.Power QADuality Filter
open scoped Classical

private theorem same {B : Type} [Finite B] (U : Ultrafilter ℕ) (f : ℕ → B) :
    ∃ j, ∀ᶠ i in (U : Filter ℕ), f i = f j := by
  have h : ∃ᶠ i in (U : Filter ℕ), ∃ z, f i = z :=
    (Eventually.of_forall fun i => ⟨f i,rfl⟩).frequently
  obtain ⟨z,hz⟩ := frequently_exists.mp h
  obtain ⟨j,hj⟩ := hz.exists
  exact ⟨j,by rw [hj]; exact Ultrafilter.frequently_iff_eventually.mp hz⟩

variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a : ℕ} [hp : Fact p.Prime] (C : Piece A p a)
local notation "π" => Coeff.pi p a

private theorem match_digit (x : ℕ → C.lattice) (U : Ultrafilter ℕ) (n : ℕ) :
    ∃ j, ∀ᶠ i in (U : Filter ℕ), (x i).val.val n = (x j).val.val n := by
  let D := Change.D A p a k
  have : Finite (level D n) := finite_level p a A n
  let f : ℕ → level D n := fun i => ⟨(x i).val.val n,
    (level.mem D n).mpr (QADuality.Trace.killed A (x i).val n)⟩
  obtain ⟨j,hj⟩ := same (B := ↥(level D n)) U f
  exact ⟨j,hj.mono fun _ hi => congrArg Subtype.val hi⟩

theorem projected_clusters : clusters π C.lattice := by
  intro x
  let U := Ultrafilter.of (atTop : Filter ℕ)
  choose j hj using match_digit C x U
  let y : QAInterp.Trace A p a := ⟨fun n => (x (j n)).val.val n,by
    refine ⟨(x (j 0)).val.prop.1,fun n => ?_⟩
    obtain ⟨i,h₁,h₀⟩ := ((hj (n+1)).and (hj n)).exists
    dsimp only
    rw [← h₁,← h₀]
    exact (x i).val.prop.2 n⟩
  have hy : y ∈ C.lattice := by
    apply (C.range_iff _).mpr
    intro n
    exact (C.range_iff _).mp (x (j n)).prop n
  refine ⟨⟨y,hy⟩,fun n => ?_⟩
  apply Frequently.filter_mono _ (Ultrafilter.of_le (atTop : Filter ℕ))
  apply Eventually.frequently
  filter_upwards [hj n] with i hi
  apply (C.multiples_iff _ n).mp
  exact (value_zero _ n).mp (sub_eq_zero.mpr hi)

theorem projected_uniform
    (point : ∀ x : C.lattice, x ≠ 0 → ∃ n, fills π (fun g => C.representation g) x n) (u : ℕ) :
    ∃ n : ℕ, ∀ x ∉ multiples π u C.lattice, fills π (fun g => C.representation g) x n :=
  uniform π _ (projected_clusters C) point u

end MRScout.OrbitDepth
#print axioms MRScout.OrbitDepth.projected_clusters
#print axioms MRScout.OrbitDepth.projected_uniform
