import Bridge.ProcyclicMarginsProfiles

/-!
# Exhaustive alternatives for actual irreducible residual images

Combine both weighted frequencies with the image dichotomy. The
positive constants have uniform lower bounds in the cyclic quotient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


variable {G H X : Type} [CommGroup G] [Fintype G] [CommGroup H] [Finite H]
variable (π : G →* H) {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {l : Filter X} {T : X → ℝ} {D S : Subgroup G → ℕ → X → ℝ}

def secondAlpha (p : Nat.Primes) := alpha π p / ((p.val : ℝ)^2-1)

/-- The ratio of wide to narrow nominal activity is at most 1/8. -/
theorem second_le [Nontrivial H] [IsCyclic H]
    (sur : Function.Surjective π) (hp : 3 ≤ p.val) :
    secondAlpha π p ≤ alpha π p / 8 := by
  have h : (3 : ℝ) ≤ p.val := by exact_mod_cast hp
  exact div_le_div_of_nonneg_left (alpha_pos π p sur).le (by norm_num) (by nlinarith)


structure Narrow (l : Filter X) (T A B L : X → ℝ) (a b : ℝ) : Prop where
  pos : 0 < a
  small : b ≤ a/8
  first : Slope l T A a
  second : Slope l T B b
  selected : Slope l T L (19*a/20)

structure Wide (l : Filter X) (T A B L : X → ℝ) (b : ℝ) : Prop where
  pos : 0 < b
  rare : Slope l T A 0
  all : Slope l T B b
  selected : Slope l T L (19*b/20)

theorem split [Nontrivial H] [IsCyclic H]
    (sur : Function.Surjective π) (hpG : IsPGroup p.val G) (hp : 3 ≤ p.val)
    (hi : (residual E p).IsIrreducible) (all : Frequencies l T E p D 1)
    (chosen : Frequencies l T E p S (19/20)) :
    (Function.Surjective (residual E p).asGroupHom ∧
      Narrow l T (volume π D 1) (volume π D 2) (volume π S 1)
        (alpha π p) (secondAlpha π p)) ∨
    ((¬ p.val ∣ Nat.card (residual E p).asGroupHom.range) ∧
      Wide l T (volume π D 1) (volume π D 2) (volume π S 2) (beta π E p)) := by
  rcases residual_dichotomy E p hp hi with hf | ⟨hd,_⟩
  · obtain ⟨h₁,h₂⟩ := all.full π hpG hp hf
    rw [one_mul] at h₁ h₂
    refine Or.inl ⟨hf,alpha_pos π p sur,second_le π sur hp,h₁,h₂,?_⟩
    simpa only [div_mul_eq_mul_div] using (chosen.full π hpG hp hf).1
  · obtain ⟨h₁,h₂⟩ := all.coprime π hpG hp hi hd
    rw [one_mul] at h₂
    refine Or.inr ⟨hd,beta_pos π E p sur,h₁,h₂,?_⟩
    simpa only [div_mul_eq_mul_div] using (chosen.coprime π hpG hp hi hd).2

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.second_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.split
