import MRField.Release.QADualityBilateral
import MRField.Release.QADualityColors
import MRField.Release.QADualityCompare
import MRField.Release.QADualityCyclotomic
import MRField.Release.QADualityFraction
import MRField.Release.QADualityPiece
import MRField.Release.QADualitySimple
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Bounds.Basic
import MRField.Release.Section8Orbit

/-! # Clearing powers in the closure of an orbit span

Only finitely many representatives of the first digit require denominators.
The exponent for the remaining digits follows by linearity.
-/
noncomputable section
set_option autoImplicit false
namespace MRScout.OrbitDepth
open MRChecks.Power Submodule
variable {R M V : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup V]
    {π : R} {U : Submodule R M} {p : ℕ} {i : M →+ V}

def hull (π : R) (U : Submodule R M) : Submodule R M :=
  ⨅ n : ℕ, U ⊔ multiples π n M

theorem in_hull (x : M) : x ∈ hull π U ↔ ∀ n, x ∈ U ⊔ multiples π n M :=
  Submodule.mem_iInf (fun n : ℕ => U ⊔ multiples π n M)

theorem to_hull : U ≤ hull π U := le_iInf (fun _ => le_sup_left)

/-- A rational vector becomes integral in the closure after clearing a p-power. -/
def cleared (π : R) (U : Submodule R M) (p : ℕ) (i : M →+ V) (v : V) : Prop :=
  ∃ n : ℕ, ∃ y ∈ hull π U, i y = (p^n : ℕ) • v

theorem cleared_base {y : M} (hy : y ∈ U) : cleared π U p i (i y) :=
  ⟨0,y,to_hull hy,by simp⟩

theorem cleared_zero : cleared π U p i 0 :=
  ⟨0,0,(hull π U).zero_mem,by simp⟩

theorem cleared_add {v w : V} (h : cleared π U p i v) (k : cleared π U p i w) :
    cleared π U p i (v+w) := by
  obtain ⟨n,y,hy,ey⟩ := h
  obtain ⟨m,z,hz,ez⟩ := k
  refine ⟨n+m,p^m • y + p^n • z,(hull π U).add_mem
    ((hull π U).nsmul_mem hy _) ((hull π U).nsmul_mem hz _),?_⟩
  rw [map_add,map_nsmul,map_nsmul,ey,ez,smul_add,pow_add,smul_smul,smul_smul,mul_comm (p^m)]

theorem integral {v : M} (inj : Function.Injective i) {e : ℕ} (hp : (p : R) ∣ π^e)
    (h : cleared π U p i (i v)) :
    ∃ n : ℕ, π^n • v ∈ hull π U := by
  obtain ⟨n,y,hy,ey⟩ := h
  have eq : y = (p^n : ℕ) • v := inj (ey.trans (map_nsmul i _ _).symm)
  obtain ⟨a,ha⟩ := pow_dvd_pow_of_dvd hp n
  refine ⟨e*n,?_⟩
  rw [pow_mul,ha,mul_comm,mul_smul,← Nat.cast_pow, Nat.cast_smul_eq_nsmul,← eq]
  exact (hull π U).smul_mem _ hy

/-- The first digit suffices, even when M is not finite over the global order. -/
theorem first_digit [Finite (M ⧸ multiples π 1 M)]
    (h : ∀ v : M, ∃ n : ℕ, π^n • v ∈ hull π U) :
    ∃ n, multiples π n M ≤ U ⊔ multiples π (n+1) M := by
  classical
  let B := multiples π 1 M
  let f : (M ⧸ B) → M := Function.surjInv (Submodule.Quotient.mk_surjective B)
  choose r hr using fun t => h (f t)
  obtain ⟨n,hn⟩ := (Set.finite_range r).bddAbove
  refine ⟨n,?_⟩
  rintro _ ⟨x,rfl⟩
  let d : M ⧸ B := Submodule.Quotient.mk x
  have hd : d = Submodule.Quotient.mk (f d) :=
    (Function.surjInv_eq (Submodule.Quotient.mk_surjective B) d).symm
  have small : x - f d ∈ B := (Submodule.Quotient.eq (p := B)).mp hd
  have top : π^n • f d ∈ hull π U := by
    have step := (hull π U).smul_mem (π^(n-r d)) (hr d)
    rwa [← mul_smul,← pow_add,Nat.sub_add_cancel (hn (Set.mem_range_self d))] at step
  have bot : π^n • x - π^n • f d ∈ multiples π (n+1) M := by
    obtain ⟨y,hy⟩ := small
    exact ⟨y,by rw [← smul_sub,hy,pow_one,← mul_smul,pow_succ]⟩
  have a := (in_hull _).mp top (n+1)
  have b : π^n • x - π^n • f d ∈ U ⊔ multiples π (n+1) M :=
    Submodule.mem_sup.mpr ⟨0,U.zero_mem,_,bot,zero_add _⟩
  simpa using (U ⊔ multiples π (n+1) M).add_mem b a

end MRScout.OrbitDepth
#print axioms MRScout.OrbitDepth.integral
#print axioms MRScout.OrbitDepth.first_digit

/-! # Passing through the local cyclotomic field using the integral point digits -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace MRScout.OrbitDepth
open MRChecks.Power QADuality Submodule
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {π : R} {U : Submodule R M} {p a : ℕ} [hp : Fact p.Prime]
local notation "F" => Cyclo.L p a
local notation "ζ" => Cyclo.zeta p a
variable {V : Type} [AddCommGroup V] [Module (Cyclo.L p a) V] {i : M →+ V}

/-- Integral p-adic scalars act through ordinary integers at each finite level. -/
def reads (π : R) (p a : ℕ) [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (Cyclo.L p a) V] (f : M →+ V) : Prop :=
  ∀ (z : ℤ_[p]) (x : M), ∃ y : M,
    f y = (algebraMap ℚ_[p] (Cyclo.L p a) ((algebraMap ℤ_[p] ℚ_[p]) z)) • f x ∧
    ∀ n, ∃ r : R, y - r • x ∈ multiples π n M

private theorem lifted (h : reads π p a i) (z : ℤ_[p]) {x : M} (hx : x ∈ hull π U) :
    ∃ y ∈ hull π U, i y = (algebraMap ℚ_[p] F ((algebraMap ℤ_[p] ℚ_[p]) z)) • i x := by
  obtain ⟨y,hy,approx⟩ := h z x
  refine ⟨y,(in_hull _).mpr ?_,hy⟩
  intro n
  obtain ⟨r,hr⟩ := approx n
  let W := U ⊔ multiples π n M
  have d : y - r • x ∈ W := Submodule.mem_sup.mpr ⟨0,U.zero_mem,_,hr,zero_add _⟩
  simpa using W.add_mem d (W.smul_mem r ((in_hull _).mp hx n))

theorem rational (h : reads π p a i) (q : ℚ_[p]) {v : V} (hv : cleared π U p i v) :
    cleared π U p i ((algebraMap ℚ_[p] F q) • v) := by
  obtain ⟨n,x,hx,eq⟩ := hv
  obtain ⟨b,z,hz⟩ := Fraction.denominator q
  obtain ⟨y,hy,ey⟩ := lifted h z hx
  refine ⟨b+n,y,hy,?_⟩
  rw [ey,eq,hz,map_mul,map_pow,map_natCast,← Nat.cast_smul_eq_nsmul F,
    ← Nat.cast_smul_eq_nsmul F,Nat.cast_pow,Nat.cast_pow,pow_add (p : F) b n,← mul_smul,← mul_smul]
  rw [mul_right_comm]

theorem generator_power {r : R} (gen : ∀ x, i (r • x) = ζ • i x)
    (j : ℕ) {v : V} (hv : cleared π U p i v) :
    cleared π U p i ((ζ^j) • v) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    obtain ⟨n,y,hy,eq⟩ := ih
    refine ⟨n,r • y,(hull π U).smul_mem _ hy,?_⟩
    rw [gen,eq,pow_succ' ζ,mul_smul,smul_comm]

theorem scalar {r : R} (gen : ∀ x, i (r • x) = ζ • i x)
    (h : reads π p a i) (c : F) {v : V} (hv : cleared π U p i v) :
    cleared π U p i (c • v) := by
  obtain ⟨g,rfl⟩ := (Cyclo.basis p a).exists_eq_aeval' c
  rw [Cyclo.generator]
  induction g using Polynomial.induction_on' with
  | add g k hg hk =>
    rw [map_add,add_smul]
    exact cleared_add hg hk
  | monomial j q =>
    rw [Polynomial.aeval_monomial,mul_smul]
    exact rational h q (generator_power gen j hv)

end MRScout.OrbitDepth
#print axioms MRScout.OrbitDepth.rational
#print axioms MRScout.OrbitDepth.generator_power
#print axioms MRScout.OrbitDepth.scalar

/-! # From a simple rational summand to orbit generation in one digit -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace MRScout.OrbitDepth
open MRChecks.Power QADuality Submodule OAI.NumberTheory.Transcendence.Groups

section Span
variable {K G V : Type} [Field K] [Monoid G] [AddCommGroup V] [Module K V]
    {τ : Representation K G V} {P : Submodule K V}

theorem simple_span (simple : Constituents.Simple τ P) {w : V} (hw : w ∈ P) (nw : w ≠ 0) :
    span K (Set.range fun g => τ g w) = P := by
  let Q := span K (Set.range fun g => τ g w)
  refine simple.minimal Q (span_le.mpr ?_) ?_ ?_
  · rintro _ ⟨g,rfl⟩
    exact simple.stable g hw
  · intro g v hv
    have le : Q ≤ Q.comap (τ g) := by
      apply span_le.mpr
      rintro _ ⟨h,rfl⟩
      change τ g (τ h w) ∈ Q
      exact subset_span ⟨g*h,by dsimp only; rw [map_mul]; rfl⟩
    exact le hv
  · intro e
    have mem : w ∈ Q := subset_span ⟨1,by dsimp only; rw [map_one]; rfl⟩
    rw [e] at mem
    exact nw ((Submodule.mem_bot _).mp mem)

end Span

variable {R M G H : Type} [CommRing R] [AddCommGroup M] [Module R M] [Monoid G]
    {p a : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V] [Module (Cyclo.L p a) V]
    {τ : Representation (Cyclo.L p a) G V} {P : Submodule (Cyclo.L p a) V}
    {π : R} (ρ : H → Module.End R M) (i : M →+ V)
local notation "F" => Cyclo.L p a
local notation "ζ" => Cyclo.zeta p a

theorem pointwise [Finite (M ⧸ multiples π 1 M)]
    (inj : Function.Injective i) {e : ℕ} (ram : (p : R) ∣ π^e)
    {r : R} (gen : ∀ x, i (r • x) = ζ • i x) (lift : reads π p a i)
    (simple : Constituents.Simple τ P) (inside : ∀ x, i x ∈ P)
    (act : ∀ (g : G) (x : M), ∃ t : H, τ g (i x) = i (ρ t x))
    (x : M) (nx : x ≠ 0) : ∃ n, fills π ρ x n := by
  let U := span R (Set.range fun g => ρ g x)
  have ne : i x ≠ 0 := fun h => nx (inj (h.trans (map_zero i).symm))
  apply first_digit (U := U)
  intro y
  apply integral inj ram
  have hy : i y ∈ span F (Set.range fun g => τ g (i x)) := by
    rw [simple_span simple (inside x) ne]
    exact inside y
  suffices ext : ∀ v ∈ span F (Set.range fun g => τ g (i x)), cleared π U p i v from
    ext _ hy
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g,rfl⟩ := hv
    obtain ⟨t,ht⟩ := act g x
    dsimp only
    rw [ht]
    exact cleared_base (subset_span ⟨t,rfl⟩)
  | zero => exact cleared_zero
  | add _ _ _ _ ih ih' => exact cleared_add ih ih'
  | smul c _ _ ih => exact scalar gen lift c ih

end MRScout.OrbitDepth
#print axioms MRScout.OrbitDepth.simple_span
#print axioms MRScout.OrbitDepth.pointwise

/-! # Integral p-adic scalars preserve the projected lattice, digit by digit -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7800
namespace MRScout.OrbitDepth
open MRField Orbit SAV QAInterp MRChecks.Power QADuality
open AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
  {n : Type} [Fintype n] [DecidableEq n] {p a : ℕ} [hp : Fact p.Prime]
  (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A) (C : Piece A p a)
local notation "π" => Coeff.pi p a
local notation "F" => Cyclo.L p a

def chart : C.lattice →+ (n → F) :=
  (Comparison.embed p a e).comp C.lattice.subtype.toAddMonoidHom

omit [DecidableEq n] in
theorem faithful : Function.Injective (chart e C) :=
  fun _ _ h => Subtype.ext (Comparison.injective p a e h)

omit [DecidableEq n] [Fintype n] in
theorem reads_scalars : reads (M := ↥C.lattice) (V := n → F) π p a (chart e C) := by
  intro z x
  obtain ⟨u,hu⟩ := Comparison.scalar_action p a e z
  have step (r : ℕ) : (u.tate x.val).val r = Scalars.repr z r • x.val.val r :=
    congrArg Subtype.val (scalar_level A z (QADuality.Trace.digit_killed A x.val r))
  have mem : u.tate x.val ∈ C.lattice := by
    apply (C.range_iff _).mpr
    intro r
    have eq : QADuality.Trace.digitAt A (u.tate x.val) r =
        Scalars.repr z r • QADuality.Trace.digitAt A x.val r :=
      Subtype.ext (step r)
    rw [eq]
    exact C.proj.e.range.nsmul_mem ((C.range_iff _).mp x.prop r) _
  let y : C.lattice := ⟨u.tate x.val,mem⟩
  refine ⟨y,hu x.val,fun r => ⟨(Scalars.repr z r : Coeff.O p a),?_⟩⟩
  rw [Nat.cast_smul_eq_nsmul]
  apply (C.multiples_iff _ r).mp
  exact (value_zero _ r).mp (sub_eq_zero.mpr (step r))

end MRScout.OrbitDepth
#print axioms MRScout.OrbitDepth.faithful
#print axioms MRScout.OrbitDepth.reads_scalars

/-! # The finite orbit bound for an actual rational constituent -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 110000
set_option maxRecDepth 7800
namespace MRScout.OrbitDepth
open MRField Orbit MRChecks.Power QADuality
open AlgebraicGeometry OAI.NumberTheory.Transcendence
open Groups RSys MumfordTate MRScout.Abelian
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
  {n : Type} [Fintype n] [DecidableEq n] {p a : ℕ} [hp : Fact p.Prime]
  {X : Sys K n} {hc : X.ArithmeticComparison}
  (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A) (C : Piece A p a)
local notation "π" => Coeff.pi p a
local notation "F" => Cyclo.L p a

omit [DecidableEq n] [Fintype n] in
theorem chart_translate (y : C.lattice) :
    chart e C (show ↥C.lattice from Coeff.z p a • y) =
      Cyclo.zeta p a • chart e C y :=
  Comparison.translate p a e y.val

theorem chart_galois (hc : X.ArithmeticComparison) (read : Digits.Reads (Comparison.prime p) X e)
    (g : GK K) (y : C.lattice) :
    ∃ t : SAV.GK K, Betti.model hc p a g (chart e C y) = chart e C (C.representation t y) :=
  ⟨Fields.absolute K g,(Comparison.galois p a e read g y.val).symm⟩

omit [DecidableEq n] [Fintype n] in
theorem inside (y : C.lattice) : chart e C y ∈ Comparison.space p a e C :=
  Submodule.subset_span (Set.mem_range_self (f := fun z : C.lattice =>
    Comparison.embed p a e z.val) y)

theorem orbit_digit (read : Digits.Reads (Comparison.prime p) X e)
    (simple : Constituents.Simple (Betti.model hc p a) (Comparison.space p a e C))
    (x : C.lattice) (hx : x ≠ 0) :
    ∃ d, fills π (fun g => C.representation g) x d := by
  exact @pointwise (Coeff.O p a) ↥C.lattice (GK K) (SAV.GK K)
    inferInstance inferInstance inferInstance inferInstance
    p a hp (n → F) inferInstance inferInstance
    (Betti.model hc p a) (Comparison.space p a e C) π
    (fun g => C.representation g) (chart e C) (C.finite 1)
    (faithful e C) (Coeff.e p a) (Coeff.ramified p a).symm.dvd
    (Coeff.z p a) (chart_translate e C) (reads_scalars e C) simple
    (inside e C) (chart_galois e C hc read) x hx

/-- This is precisely the finite orbit inequality with one extra digit. -/
def concrete (C : Piece A p a) (d u : ℕ) : Prop :=
  ∀ x ∉ multiples π u C.lattice, fills π (fun g => C.representation g) x d

theorem orbit_bound (read : Digits.Reads (Comparison.prime p) X e)
    (simple : Constituents.Simple (Betti.model hc p a) (Comparison.space p a e C))
    (u : ℕ) : ∃ d, concrete C d u :=
  projected_uniform C (orbit_digit e C read simple) u

omit [NumberField K] in
theorem concrete.more {d u t : ℕ} (h : concrete C d u) (le : d ≤ t) : concrete C t u :=
  fun x hx => increase π _ (h x hx) le

end MRScout.OrbitDepth
#print axioms MRScout.OrbitDepth.orbit_digit
#print axioms MRScout.OrbitDepth.orbit_bound
#print axioms MRScout.OrbitDepth.concrete.more

/-! # One orbit depth for both projected sides and all indices -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7800
namespace MRScout.OrbitDepth
open QADuality QADuality.Betti
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence
open Groups RSys MumfordTate Arith.Local AGp MRScout.Abelian
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
    {p a : ℕ} [hp : Fact p.Prime] {X : Sys K n} {M : MHS n} {A : SAV.AbVar K}
    {m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n} {hi : m.Integral}
    {hc : X.ArithmeticComparison} (S : Splitting A m hi hc p a) (B : Polarization A K)
    (hh : X.HasMHS RI.hod M) (hk : M.F 0 = LinearMap.ker m.period)
    (read : Digits.Reads (Comparison.prime p) X (m.int hi)) (hr : Reductive X.group)
local notation "side" => Choice.side (projected S B)

include hh hk read hr in
theorem paired_depth (u : ℕ) :
    ∃ d, ∀ i : S.I, ∀ b : Bool, concrete (side i b) d u := by
  have one (j : S.I × Bool) : ∃ d, concrete (side j.1 j.2) d u := by
    rcases j with ⟨i,b⟩
    cases b
    · exact orbit_bound (m.int hi) _ read (direct_simple S B i) u
    · exact orbit_bound (m.int hi) _ read (opposite_simple S B hh hk read hr i) u
  choose d hd using one
  obtain ⟨t,ht⟩ := (Set.finite_range d).bddAbove
  exact ⟨t,fun i b => concrete.more _ (hd (i,b)) (ht (Set.mem_range_self (i,b)))⟩

end MRScout.OrbitDepth
#print axioms MRScout.OrbitDepth.paired_depth
