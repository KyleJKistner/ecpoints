import MRField.Release.Selmer.OldPrimes
import MRField.Release.Selmer.Comparison

/-!
# From the twisted differential to the Frobenius difference

The cochains displayed here live on a common finite quotient in the
application. The complex C may be much larger, for instance the original
continuous cochains. We need compatibility with inflation only on a
specified family of triples. There is no assertion that the cohomology
of a finite quotient computes continuous cohomology.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.EquationSix

open Frobenius Boundary Comparison Matrix DualNumber TrivSqZeroExt
open scoped Selmer.Pairing

variable {R W Γ ι S U C₀ C₁ C₂ C₃ : Type*} [CommRing R] [StarRing R]
  [AddCommGroup W] [Module R W] [Group Γ] {f : Translation.Form R W}
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module R[ε] C₀] [Module R[ε] C₁] [Module R[ε] C₂] [Module R[ε] C₃]
  {d₀ : C₀ →ₗ[R[ε]] C₁} {D : C₁ →ₗ[R[ε]] C₂} {d₂ : C₂ →ₗ[R[ε]] C₃}
  {N : Matrix ι ι R[ε]}
  {A : Sites Γ S} {c : Cochain f Γ ι} {d : Direction Γ R}
  {B : Cups D} {tr : A.Top R →ₗ[R] R}

abbrev Two (A : Sites Γ S) (W : Type*) := (Γ → Γ → W) × (∀ v, A.D v → W)

/-- The unprojected product with a degree-two triple whose positive
component is zero. Only the global coordinate of the second input enters. -/
def product (A : Sites Γ S) (c : Cochain f Γ ι) (z : Two A W) (x : Γ → W) :
    A.Top R :=
  (fun g h l => f.pair (z.1 g h) (c.L (g*h) (x l)),
   fun v g h => f.pair (z.2 v g) (c.L (A.loc v g) (x (A.loc v h))))

/-- (A.1) on any constant lift with a closed positive component.
The restriction and positive maps are constant. -/
def delta (A : Sites Γ S) (c : Cochain f Γ ι) (d : Direction Γ R)
    (x : Γ → W) (p : ∀ v, A.D v → W) (u : S → W) : Two A (W × W) :=
  (fun g h => twist c d g (x h,0) - (x (g*h),0) + (x g,0),
   fun v g => (x (A.loc v g) - p v g,0) + minusDh c d (u v) (A.loc v g))

def coord (l : W × W → W) (z : Two A (W × W)) : Two A W :=
  (fun g h => l (z.1 g h), fun v g => l (z.2 v g))

/-- Compatibility with (A.1) and (A.3) under inflation.
U can index any collection of positive cycles whose images factor through
the chosen groups. The two formulas hold for all x, p, u and z, before
choosing a basis, a cup primitive, or the marked reciprocity values. -/
structure Realization (A : Sites Γ S) (c : Cochain f Γ ι) (d : Direction Γ R)
    (B : Cups D) (tr : A.Top R →ₗ[R] R) (U : Type*) where
  inc : U → ∀ v, A.D v → W
  one : (Γ → W) → U → (S → W) → C₁
  two : Two A W →+ C₂
  differential : ∀ x p u,
    let z := delta A c d x (inc p) u
    D (one x p u) = two (coord Prod.fst z) + (ε : R[ε]) • two (coord Prod.snd z)
  pairing : ∀ z x p u, (B.P (two z) (one x p u)).fst = tr (product A c z x)

namespace Realization
variable (J : Realization A c d B tr U) (p : ι → U) (u : S → ι → W)

def lift (i : ι) : C₁ := J.one (fun g => c.x g i) (p i) (fun v => u v i)

def Cycles : Prop :=
  ∀ i v g, c.x (A.loc v g) i - J.inc (p i) v g = c.L (A.loc v g) (u v i) - u v i

def variation (A : Sites Γ S) (c : Cochain f Γ ι) (d : Direction Γ R)
    (u : S → ι → W) (i : ι) : Two A W :=
  (fun g h => (dx c d i g h).2, fun v g => (minusDh c d (u v i) (A.loc v g)).2)


theorem lift_d (hc : J.Cycles p u) (i : ι) :
    D (J.lift p u i) = (ε : R[ε]) • J.two (variation A c d u i) := by
  let z := delta A c d (fun g => c.x g i) (J.inc (p i)) (fun v => u v i)
  have h : coord Prod.fst z = 0 := by
    apply Prod.ext
    · funext g l
      change (dx c d i g l).1 = 0
      rw [dx_exact]
    · funext v g
      change c.x (A.loc v g) i - J.inc (p i) v g +
        (minusDh c d (u v i) (A.loc v g)).1 = 0
      rw [hc, minusDh_exact]
      dsimp only
      abel
  have hv : coord Prod.snd z = variation A c d u i := by
    apply Prod.ext
    · rfl
    · funext v g
      exact zero_add _
  rw [lift, J.differential]
  change J.two (coord Prod.fst z) + (ε : R[ε]) • J.two (coord Prod.snd z) = _
  rw [h, hv, map_zero, zero_add]

theorem read_cup (hc : J.Cycles p u) (i j : ι) :
    (B.P (D (J.lift p u i)) (J.lift p u j)).snd = tr (A.actual c d u i j) := by
  rw [J.lift_d p u hc, B.pL, DualNumber.snd_mul, fst_eps, zero_mul,
    snd_eps, one_mul, zero_add, lift, J.pairing]
  rfl


variable [Fintype ι] [DecidableEq ι]
  (T : Reduction.Contraction d₀ D d₂ (Reduction.action N))

/-- The ordinary part vanishes because the old cycles actually lift the
chosen classes. No zero-order matrix equality is an input. -/
theorem zero_old (hc : J.Cycles p u)
    (same : ∀ i, Same d₀ ((Frame.ofContraction T).X i) (J.lift p u i))
    (i j : ι) : (N j i).fst = 0 := by
  obtain ⟨v,w,hw⟩ := same i
  have hd := J.lift_d p u hc i
  have h0 : D (d₀ v) = 0 := LinearMap.congr_fun T.d₁d₀ v
  have col : D ((Frame.ofContraction T).X i) =
      T.i₂ (N.mulVec (Pi.single i 1)) := LinearMap.congr_fun T.incl _
  rw [hw, map_add D, map_add D, col, h0, add_zero, map_smul] at hd
  have hj := congrArg (fun z => (T.p₂ z j).fst) hd
  have hr (z) : T.p₂ (T.i₂ z) = z := LinearMap.congr_fun T.retract₂ z
  simpa [hr, Matrix.mulVec_single_one] using hj

open OldPrimes

variable [DecidableEq S] [Fintype S] {old : Finset S} {k : R}
  (K : Kummer A c.χ old)

/-- In the basis of the contraction, put the degree-two coordinates
in dual form. The coefficient matrix is the ordinary transpose of the
Frobenius difference calculated from the normalized primitive. -/
theorem equation_six {t : R[ε]} (ht : t + t = 1)
    (hc : J.Cycles p (OldPrimes.extend A c u))
    (same : ∀ i, Same d₀ ((Frame.ofContraction T).X i)
      (J.lift p (OldPrimes.extend A c u) i))
    (ho : OldData A old c u)
    (marks : ∀ v, v = A.q₀ ∨ v = A.q₁ → c.Silent (A.σ v) ∧ K.unramified c v)
    (test : ∀ v, v ∈ old ∨ v = A.q₀ ∨ v = A.q₁ → A.generatorTest c d tr k v)
    (fixed : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ g, d.ψ (A.loc v g) = 0)
    (kills : ∀ a, tr (A.compact c.χ a) = 0) (real : star k = k) :
    let b := K.prepare c u (show t.fst + t.fst = 1 from congrArg fst ht)
    (Frame.ofContraction T).matrix B t = Pairing.deform 0
      (k • (b.value (A.σ A.q₁) - b.value (A.σ A.q₀))ᵀ) := by
  have half : t.fst + t.fst = 1 := congrArg fst ht
  let b := K.prepare c u half
  have symm : b.Symmetric := (K.simultaneous c u half ho).2.2.2.1
  have z := J.zero_old p _ T hc same
  have herm (v : S) (hv : v = A.q₀ ∨ v = A.q₁) (i j : ι) :
      star (b.value (A.σ v) j i) = b.value (A.σ v) i j :=
    congrArg (fun m => m i j) (b.value_hermitian symm (marks v hv).1)
  have he (i j : ι) : tr (A.actual c d (OldPrimes.extend A c u) i j) =
      k * (b.value (A.σ A.q₁) i j - b.value (A.σ A.q₀) i j) :=
    K.evaluate c u half ho marks test fixed kills i j
  apply Matrix.ext
  intro j i
  obtain ⟨h0,h1⟩ := (Frame.ofContraction T).read B t T.d₁d₀ (z i) (z j) (same i) (same j)
  apply TrivSqZeroExt.ext
  · exact h0
  · rw [h1, J.read_cup p _ hc, J.read_cup p _ hc, he, he, StarMul.star_mul, star_sub,
      real, herm A.q₁ (Or.inr rfl), herm A.q₀ (Or.inl rfl)]
    change t.fst * (k * _ + _ * k) = k * (b.value (A.σ A.q₁) i j - b.value (A.σ A.q₀) i j)
    rw [mul_comm _ k, ← add_mul, ← mul_assoc, mul_add, ← add_mul, half, one_mul]


end Realization
end Selmer.EquationSix

#print axioms Selmer.EquationSix.Realization.lift_d
#print axioms Selmer.EquationSix.Realization.read_cup
#print axioms Selmer.EquationSix.Realization.zero_old
#print axioms Selmer.EquationSix.Realization.equation_six

