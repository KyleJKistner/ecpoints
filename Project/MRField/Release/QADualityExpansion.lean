import MRField.Release.QADualitySpan
import MRField.Release.QADualityIntegral
import MRField.Release.QADualityProjection

/-!
# Simultaneous expansions of a prescribed pair

A projector may be supplied externally. Membership of the first action
in the geometric algebra suffices. The unique adjoint on the divisible
primary group identifies the other action with the partner in the same
finite expansion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8500
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open MRField Orbit MRScout MRScout.Abelian MRScout.Lattice
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] [Algebra K ℂ]
    [IsScalarTower k K ℂ] (A : SAV.AbVar k)
    {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => SAV.GK K
local notation "V" => Change.fibre A p a K
local notation "X" => Tors A p a K
local notation "E" => param A p a K
local notation "R" => AddMonoid.End X
local notation "Q" => Fraction.RatRing p R
local notation "ι" => Fraction.lift p R
local notation "res" => restrictRing p V

variable {A T j} {u v z : AddMonoid.End (Tors A p a K)} {hT : T.Positive}
    {x : Fraction.RatRing p (AddMonoid.End (Tors A p a K))}
local notation "H" => IntegralPair A T j hT (p := p) (a := a)

theorem Arithmetic.unique (hT : T.Positive) (h : Arithmetic A T j u v)
    (k' : Arithmetic A T j u z) : v = z := by
  let φ : G →* Indices p a := 1
  have hc : IsLocallyConstant φ := IsLocallyConstant.const _
  obtain ⟨n,hn,ctrl⟩ := Bounds.uniform A T hT
  have r₀ := ramified p a (pointAction A K) φ hc
  exact Paired.unique (Primary.bound r₀ (Balanced.bound A T j φ hc hn ctrl))
    (Primary.exhausts r₀) (h.paired φ hc) (k'.paired φ hc)

theorem Arithmetic.scale (h : Arithmetic A T j u v) (c : ℤ_[p]) :
    Arithmetic A T j (c • u) (c • v) := by
  rw [Algebra.smul_def,Algebra.smul_def,(Algebra.commutes c v)]
  exact (Arithmetic.padic c).mul h

theorem Arithmetic.multiple (h : Arithmetic A T j u v) (m : ℕ) :
    Arithmetic A T j (m • u) (m • v) := by
  rw [nsmul_eq_mul,nsmul_eq_mul,(Nat.cast_commute m v).eq]
  exact (Arithmetic.nat m).mul h

theorem Blend.arithmetic (h : Blend ℤ_[p] res H u v) : Arithmetic A T j u v := by
  induction h with
  | pure h => exact h.arith
  | add _ _ e f => exact e.add f
  | smul c _ e => exact e.scale c

theorem expansion (hT : T.Positive) (hx : x ∈ generated A p a K) :
    Expand res (IntegralPair A T j hT) x := by
  unfold generated at hx
  refine Expand.of_mem IntegralPair.one (fun h g => h.mul g) ?_ hx
  intro y hy
  rcases hy with ⟨f,rfl⟩|hy
  · obtain ⟨m,hm,g,hg⟩ := Rosati.exists_adjoint A T hT f
    refine Expand.multiple hm (IntegralPair.of_period (m • f) g hg) ?_
    change res (geom A p a K (m • f)) = m • res (geom A p a K f)
    rw [map_nsmul,map_nsmul]
  · rw [Set.mem_singleton_iff] at hy
    subst y
    exact Expand.pure IntegralPair.parameter

theorem expansion_of_arithmetic (hT : T.Positive) (h : Arithmetic A T j u v)
    (hu : ι u ∈ generated A p a K) :
    ∃ m : ℕ, Blend ℤ_[p] res (IntegralPair A T j hT) (p^m • u) (p^m • v) := by
  let : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨m,z,hz⟩ := (expansion (j := j) hT hu).power (faithful A)
  have eq := hz.arithmetic.unique hT (h.multiple (p^m))
  exact ⟨m,eq ▸ hz⟩

theorem Projection.expansion (P : Projection A T j x) (hT : T.Positive)
    (hx : x ∈ generated A p a K) :
    ∃ m : ℕ, Blend ℤ_[p] res (IntegralPair A T j hT)
      (p^m • P.first.e) (p^m • P.second.e) :=
  expansion_of_arithmetic hT P.arithmetic (by
    rw [P.scaled]
    exact (generated A p a K).mul_mem ((generated A p a K).pow_mem (param_mem A) _) hx)

end QADuality
#print axioms QADuality.Arithmetic.unique
#print axioms QADuality.expansion
#print axioms QADuality.expansion_of_arithmetic
#print axioms QADuality.Projection.expansion
