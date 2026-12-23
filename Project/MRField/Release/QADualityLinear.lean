import MRField.Release.QADualityBoundary
import MRField.Release.QADualityFraction
import MRField.Release.QADualityInteger

/-!
# Evaluating a finite p-adic expansion at a fixed precision

The operators U act on all geometric points, but the expansion with
p-adic coefficients acts only on the primary component. Integer
approximations act on both. Fixed-point tests commute with reduction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 510000
namespace QADuality
open MRField DiscreteAction MRScout.Lattice
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {D : AddMonoid.End M}
    {p e : ℕ} [hp : Fact p.Prime] (r : Ramified ρ D p e)
local notation "X" => AddCommGroup.primaryComponent M p
local notation "σ" => Primary.action p ρ
local notation "E" => Primary.operator p D
namespace Fixed
variable {I : Type} [Fintype I] (U : I → AddMonoid.End M) (hs : ∀ i, ρ.stable (U i))
    (hc : ∀ i, Commute (U i) D) (c : I → ℤ_[p])

def approx (n : ℕ) (x : M) : M := ∑ i, Scalars.repr (c i) n • U i x

def approxFixed (n : ℕ) (x : ρ.fixed) : ρ.fixed :=
  ∑ i, Scalars.repr (c i) n • restrict (hs i) x

def expansion : AddMonoid.End X := ∑ i, c i • Primary.operator p (U i)

def digits (Z : Division ρ D) (n : ℕ) (g : G) : X :=
  ⟨Z.z n g,AddCommGroup.mem_primaryComponent.mpr ⟨n,r.killed (Z.torsion r.stable n g)⟩⟩

def test (x : ρ.fixed) (f : ρ.fixed →+ ℤ) : ℤ_[p] :=
  ∑ i, f (restrict (hs i) x) • c i

def Null : Prop := ∀ x f, test U hs c x f = 0

def Invisible (u : AddMonoid.End X) : Prop :=
  ∀ (Z : Division ρ D) (n : ℕ), (fun g => u (digits r Z n g)) ∈ (σ).boundaries

theorem coe_approx (n : ℕ) (x : ρ.fixed) :
    (approxFixed U hs c n x).val = approx U c n x.val := by
  change (ρ.fixed.subtype) _ = _
  unfold approxFixed approx
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => map_nsmul _ _ _)

theorem test_reduce (x : ρ.fixed) (f : ρ.fixed →+ ℤ) {s n : ℕ} (h : s ≤ n) :
    PadicInt.toZModPow s (test U hs c x f) = (f (approxFixed U hs c n x) : ZMod (p^s)) := by
  unfold test approxFixed
  simp only [map_sum,Int.cast_sum,map_nsmul,map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  have e : (Scalars.repr (c i) n : ZMod (p^s)) = PadicInt.toZModPow s (c i) := by
    rw [← ZMod.cast_natCast (pow_dvd_pow p h) (Scalars.repr (c i) n),
      Scalars.read,PadicInt.cast_toZModPow _ _ h]
  rw [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,e,zsmul_eq_mul,mul_comm]

theorem null_iff :
    Null U hs c ↔ ∀ s n : ℕ, s ≤ n → ∀ x f, ((p^s : ℕ) : ℤ) ∣
      (show ℤ from (f : ρ.fixed →+ ℤ) (approxFixed U hs c n x)) := by
  constructor
  · intro h s n le x f
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← test_reduce U hs c x f le,h x f,map_zero]
  · intro h x f
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [test_reduce U hs c x f (le_refl n),map_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h _ _ le_rfl _ _

private def eval (x : X) : AddMonoid.End X →+ X := ⟨⟨fun u => u x,rfl⟩,fun _ _ => rfl⟩

theorem approx_primary (x : X) (n : ℕ) (hx : p^n • x = 0) :
    (expansion U c x).val = approx U c n x.val := by
  let j := (AddCommGroup.primaryComponent M p).subtype
  change j (eval x (∑ i, c i • Primary.operator p (U i))) = _
  unfold approx
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have ht : p^n • (Primary.operator p (U i) x) = 0 := by rw [← map_nsmul,hx,map_zero]
  rw [Algebra.smul_def]
  change j (Scalars.op (c i) (Primary.operator p (U i) x)) = _
  rw [Scalars.on_level _ _ ht,map_nsmul]
  rfl

include hc in
theorem approx_power (Z : Division ρ D) (n : ℕ) :
    (D^n) (approx U c n (Z.y n)) = approx U c n Z.base.val := by
  unfold approx
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul,← end_mul,((hc i).pow_right n).symm.eq,end_mul,Z.power]
  rfl

include hs in
theorem approx_boundary (Z : Division ρ D) (n : ℕ) (g : G) :
    ρ.boundary (approx U c n (Z.y n)) g = (expansion U c (digits r Z n g)).val := by
  rw [approx_primary _ _ _ n (Subtype.ext (r.killed (Z.torsion r.stable n g)))]
  unfold approx
  rw [boundary,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ρ.boundary (Scalars.repr (c i) n • U i (Z.y n)) g = _
  rw [boundary_nsmul,boundary_map _ (hs i)]
  rfl

end Fixed
end QADuality
#print axioms QADuality.Fixed.null_iff
#print axioms QADuality.Fixed.approx_primary
#print axioms QADuality.Fixed.approx_power
#print axioms QADuality.Fixed.approx_boundary
