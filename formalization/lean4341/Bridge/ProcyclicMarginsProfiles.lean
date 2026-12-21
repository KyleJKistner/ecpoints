import Bridge.ProcyclicMarginsCyclic
import Bridge.ProcyclicMarginsSlope
import Bridge.ProcyclicHarmonicConstants

/-!
# Weighted nominal candidate counts from actual width frequencies

The cutoff may depend on the sample. No independence across widths,
cyclic subgroups or selected sets is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


open ECPoints.Conductor ECPoints.Global.NorthBridge
variable {G H X : Type} [CommGroup G] [Fintype G] [CommGroup H]
variable (π : G →* H) {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {l : Filter X} {T : X → ℝ} {D : Subgroup G → ℕ → X → ℝ} {u : ℝ}

/-- Input for one range of primes. For the full range take u = 1,
for the selected range take u = 19 / 20. -/
def Frequencies (l : Filter X) (T : X → ℝ) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (p : Nat.Primes) (D : Subgroup G → ℕ → X → ℝ) (u : ℝ) :=
  ∀ C ∈ cyclicSubgroups G, ∀ n, Nat.card C = p.val^(n+1) →
    ∀ d, Slope l T (D C d) (u * Harmonic.rate E p n d)

def volume (D : Subgroup G → ℕ → X → ℝ) (d : ℕ) (x : X) :=
  ∑ C ∈ active π, weight π C * D C d x

theorem Frequencies.vol (freq : Frequencies l T E p D u) (hpG : IsPGroup p.val G)
    {d : ℕ} {v : ℝ} (rate : ∀ n, Harmonic.rate E p n d = v) :
    Slope l T (volume π D d) (u * (v * sumWeight π)) := by
  rw [← mul_assoc]
  refine Slope.grouped _ _ fun C hc => ?_
  have hC := ((mem_active π).mp hc).1
  obtain ⟨n,ord⟩ := cyclic_order p hpG hC
  simpa only [rate n] using freq C hC n ord d


def alpha (p : Nat.Primes) := (1 / (p.val : ℝ)) * sumWeight π

def beta (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) :=
  (1 / (Nat.card (Record.Delta E p) : ℝ)) * sumWeight π

variable [Finite H]

theorem alpha_pos [Nontrivial H] [IsCyclic H] (p : Nat.Primes)
    (sur : Function.Surjective π) : 0 < alpha π p :=
  mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr p.property.pos))
    (zero_lt_one.trans_le (weight_floor π sur))

theorem beta_pos [Nontrivial H] [IsCyclic H]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (sur : Function.Surjective π) : 0 < beta π E p := by
  let _ := Record.units_finite p
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))
    (zero_lt_one.trans_le (weight_floor π sur))

omit [Finite H] in
theorem Frequencies.full (freq : Frequencies l T E p D u) (hpG : IsPGroup p.val G)
    (hp : 3 ≤ p.val) (hf : Function.Surjective (residual E p).asGroupHom) :
    Slope l T (volume π D 1) (u * alpha π p) ∧
    Slope l T (volume π D 2) (u * (alpha π p / ((p.val : ℝ)^2-1))) := by
  refine ⟨freq.vol π hpG (fun n => (Harmonic.rates_full E p n hp hf).1),?_⟩
  rw [alpha, mul_div_right_comm, div_div]
  exact freq.vol π hpG (fun n => (Harmonic.rates_full E p n hp hf).2.1)

omit [Finite H] in
theorem Frequencies.coprime (freq : Frequencies l T E p D u) (hpG : IsPGroup p.val G)
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range) :
    Slope l T (volume π D 1) 0 ∧
    Slope l T (volume π D 2) (u * beta π E p) := by
  constructor
  · simpa only [mul_zero,zero_mul] using freq.vol π hpG (d := 1)
      (fun n => (Harmonic.rates_coprime E p n hp hi hd).1)
  · exact freq.vol π hpG (fun n => (Harmonic.rates_coprime E p n hp hi hd).2.1)

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Frequencies.vol
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.alpha_pos
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.beta_pos

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Frequencies.full
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.Frequencies.coprime
