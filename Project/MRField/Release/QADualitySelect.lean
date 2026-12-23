import MRField.Release.QADualityLocal

/-!
# Detect a constituent on one full point tower

Clear the finitely many projection exponents simultaneously. At level
one above that exponent, triviality of every projected point class in
the full primary group would contradict Division.Full. This step only
uses the sum of the rational projections, with no orthogonality assumption.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
variable {A T j} {ι₀ : Type} [Fintype ι₀]
    {x : ι₀ → Fraction.RatRing p (AddMonoid.End (Tors A p a K))}
    (P : ∀ i, Projection A T j (x i))
local notation "D" => Change.D A p a K

namespace Projection
theorem sum (one : ∑ i, x i = 1) {N : ℕ} (big : ∀ i, (P i).l ≤ N) :
    ∑ i, E^(N-(P i).l) * (P i).first.e = E^N := by
  let : CharZero k := (algebraMap k ℂ).charZero
  apply faithful A
  rw [map_sum,map_pow]
  calc
    _ = ∑ i, (ι E)^N * x i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,map_pow,(P i).scaled,← mul_assoc,← pow_add,Nat.sub_add_cancel (big i)]
    _ = _ := by rw [← Finset.mul_sum,one,mul_one]

theorem simultaneous (one : ∑ i, x i = 1) :
    ∃ N, (∀ i, (P i).l ≤ N) ∧ ∑ i, E^(N-(P i).l) * (P i).first.e = E^N := by
  let N := Finset.univ.sup (fun i => (P i).l)
  have e : ∀ i, (P i).l ≤ N := fun i => Finset.le_sup (f := fun i => (P i).l) (Finset.mem_univ i)
  exact ⟨N,e,sum P one e⟩

end Projection

variable (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ)
local notation "τ" => Change.model A φ hc
local notation "σ" => Primary.action p τ
local notation "r₀" => ramified p a (pointAction A K) φ hc
variable (Z : Division (Change.model A φ hc) (Change.D A p a K))

def reading (n : ℕ) (g : G) : X := primaryAt A φ hc (Change.global A φ hc Z n) g

def VisibleAt (u : R) (n : ℕ) : Prop :=
  (fun g => u (reading φ hc Z n g)) ∉ (σ).boundaries

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem full_reading (hf : Z.Full) (N : ℕ) : VisibleAt φ hc Z (E^N) (N+1) := by
  rintro ⟨y,hy⟩
  obtain ⟨s,hs⟩ := AddCommGroup.mem_primaryComponent.mp y.prop
  apply hf (N+1) N (Nat.lt_succ_self N) y.val
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,pow_pos hp.out.pos _,hs⟩)
  funext g
  exact (Primary.unwrap_pow p D N (reading φ hc Z (N+1) g)).symm.trans
    (congrArg Subtype.val (congrFun hy g).symm)

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem visible_term {n : ℕ} (s : ι₀ → ℕ) (u : ι₀ → R)
    (h : VisibleAt φ hc Z (∑ i, E^(s i) * u i) n) : ∃ i, VisibleAt φ hc Z (u i) n := by
  by_contra! hn
  apply h
  have e (i : ι₀) : (fun g => (E^(s i)) (u i (reading φ hc Z n g))) ∈ (σ).boundaries := by
    obtain ⟨y,hy⟩ := Classical.not_not.mp (hn i)
    refine ⟨(E^(s i)) y,funext fun g => ?_⟩
    exact ((σ).boundary_map ((Primary.stable p (r₀).stable).pow _) _ g).trans
      (congrArg _ (congrFun hy g))
  have hs := (σ).boundaries.sum_mem (t := Finset.univ) (f := fun i g => (E^(s i)) (u i (reading φ hc Z n g))) (fun i _ => e i)
  convert hs using 1
  funext g
  rw [Finset.sum_apply]
  let ev : R →+ X := ⟨⟨fun f => f (reading φ hc Z n g),rfl⟩,fun _ _ => rfl⟩
  exact map_sum ev (fun i => E^(s i) * u i) Finset.univ

theorem select (one : ∑ i, x i = 1) (hf : Z.Full) :
    ∃ N i, VisibleAt φ hc Z (P i).first.e (N+1) := by
  obtain ⟨N,_,hs⟩ := Projection.simultaneous P one
  exact ⟨N,visible_term φ hc Z (fun i => N - (P i).l) (fun i => (P i).first.e)
    (hs.symm ▸ full_reading φ hc Z hf N)⟩

end QADuality
#print axioms QADuality.Projection.sum
#print axioms QADuality.full_reading
#print axioms QADuality.visible_term
#print axioms QADuality.select
