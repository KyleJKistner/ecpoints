import MRField.Release.QADualityCocycles
import MRField.Release.QADualityGrid
import MRField.Release.QAInterpFaces

/-! # Nonvanishing of projected cocycles under every integral shift

The component at precision n sends every adjusted multiple into the same
cohomology class as its unadjusted multiple. A level-one witness in the
divisible summand detects every smaller exponent b < n.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7800
namespace MRScout.Projected
open MRField Orbit SAV QAInterp MRChecks.Power QADuality
open scoped Classical
variable {k : Type} [Field k] {A : AbVar k}
  {p a : ℕ} [hp : Fact p.Prime] (C : Piece A p a)
local notation "G" => GK k
local notation "π" => Coeff.pi p a
local notation "T" => C.lattice

private theorem power_map {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] (r : R) (u : AddMonoid.End N) (f : M →+ N)
    (step : ∀ y, f (r • y) = u (f y)) (b : ℕ) (x : M) :
    f (r^b • x) = (u^b) (f x) := by
  induction b with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ b ih => rw [pow_succ' r,mul_smul,step,ih,pow_succ' u,end_mul]

theorem component_smul (n b : ℕ) (x : C.lattice) :
    C.component n (π^b • x) = (C.proj.operator ^ b) (C.component n x) := by
  refine power_map (M := ↥C.lattice) (N := ↥C.proj.e.range)
    π C.proj.operator (C.component n) ?_ b x
  intro y
  apply Subtype.ext
  apply Subtype.ext
  change π • y.val.val n = delta p a (Geom A) (y.val.val n)
  rw [pi_smul]

private theorem adjusted_eq {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (x y z : M) (h : f (x - y + z) = 0) :
    f y - f z = f x := by
  rw [map_add,map_sub] at h
  apply sub_eq_zero.mp
  rw [← neg_eq_zero]
  convert h using 1
  abel

variable {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}

/-- Scaling by exponent b costs at most b digits, uniformly in the shift. -/
theorem shifted_escapes (x : G → C.lattice) (h : ¬ C.KilledAt φ hc x 1)
    (c : C.lattice) {b n : ℕ} (lt : b < n) :
    ∃ g, π^b • x g - scalar p a (φ g)⁻¹ • C.representation g c + c ∉ multiples π n T := by
  by_contra! all
  apply C.primitive_all φ hc x h lt
  refine ⟨C.component n c,funext fun g => ?_⟩
  have hz : C.component n
      (π^b • x g - scalar p a (φ g)⁻¹ • C.representation g c + c) = 0 :=
    congrArg Subtype.val ((C.toLevel_zero n _).mpr (all g))
  have eq := adjusted_eq (M := ↥C.lattice) (N := ↥C.proj.e.range) (C.component n)
    (π^b • x g) (scalar p a (φ g)⁻¹ • C.representation g c) c hz
  exact (congrArg (fun y : C.proj.e.range => y - C.component n c)
    (C.component_act φ hc g n c).symm).trans (eq.trans (component_smul C n b (x g)))

end MRScout.Projected
#print axioms MRScout.Projected.component_smul
#print axioms MRScout.Projected.shifted_escapes

/-! # The same first-digit witness works at every shift on a projected grid -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7800
namespace MRScout.Projected
open MRField Orbit SAV QAInterp MRChecks.Power QADuality
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a m l M : ℕ} [hp : Fact p.Prime] (C : Piece A p a)
  (b : Bool) (F : Grid k p m a l M) (u v : Fin l → Fin M) (S : Finset (Fin l))
local notation "π" => Coeff.pi p a
local notation "χ" => F.χ (vertex u v S)
local notation "σ" => actSign p a b
local notation "X" => C.values b F u v

def adjusted (r : ℕ) (c : C.lattice) :=
  shifted F u v σ C.representation (fun I => π^r • X I) c S

theorem adjusted_primitive (h : C.Active m b χ) (r : ℕ) (c : C.lattice) :
    ∃ g, adjusted C b F u v S r c g ∉ multiples π (r+2) C.lattice := by
  obtain ⟨o,_,nz,_⟩ := C.valid b _ h
  obtain ⟨g,hg⟩ := shifted_escapes C _ nz c (Nat.lt_succ_self (r+1))
  rw [pow_succ' π,mul_smul] at hg
  exact ⟨g,hg⟩

theorem adjusted_crossed (h : C.Active m b χ) (r : ℕ) (c : C.lattice) :
    ∀ g t, adjusted C b F u v S r c (g*t) = adjusted C b F u v S r c g +
      weight F u v σ S g • C.representation g (adjusted C b F u v S r c t) := by
  obtain ⟨o,points,_,_⟩ := C.valid b _ h
  apply shifted_cross F u v σ C.representation (fun I => π^r • X I) c S
  intro g t
  change π^r • (C.value m b χ (g*t)) =
    π^r • C.value m b χ g + base F u v σ C.representation S g (π^r • C.value m b χ t)
  rw [points.cross,smul_add,map_smul]
  rfl

end MRScout.Projected
#print axioms MRScout.Projected.adjusted_primitive
#print axioms MRScout.Projected.adjusted_crossed
