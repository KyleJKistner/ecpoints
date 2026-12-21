import Bridge.HaarFiniteMarkedWidths
import Bridge.HaarFiniteOuterSample
import Bridge.PowerLocalSelectedLimit

/-!
# Width frequencies on the selected prime intervals

The initial endpoint may be included or excluded. The final omitted
interval may have size up to one ratio. Both inequalities are tested
at the original X, even when the tame law is evaluated at X / c.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top

variable {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    {n : ℕ} (order : Nat.card C = p.val^(n+1))

theorem selected_iff : ∀ᶠ X in atTop, ∀ q : Nat.Primes,
    q ∈ band selected X ↔ Central X q ∧ Selected.lower X < (q.val : ℝ) := by
  filter_upwards [central_band selected_after,
    scale_top.eventually_gt_atTop 0,eventually_gt_atTop (0 : ℝ)]
    with X h hT hx
  intro q
  have hq : (0 : ℝ) < q.val := Nat.cast_pos.mpr q.property.pos
  have eq : Real.log (X ^ (1 / scale X)) = upper X := by
    rw [Real.log_rpow hx,one_div,inv_mul_eq_div]
    rfl
  have lo : Selected.lower X < (q.val : ℝ) ↔ selected X < logPrime q :=
    Real.lt_log_iff_exp_lt hq |>.symm
  constructor
  · intro hmem
    exact ⟨h q hmem,lo.mpr (mem_band.mp hmem).1⟩
  · rintro ⟨hc,hlo⟩
    refine mem_band.mpr ⟨lo.mp hlo,?_⟩
    rw [← eq]
    exact Real.log_le_log hq hc.2

include hp hG hC order in
theorem marked_selected_count (d : ℕ) (P : ℝ → Nat.Primes → Prop)
    (hP : ∀ᶠ X : ℝ in atTop, ∀ q : Nat.Primes,
      (P X q → Selected.lower X ≤ (q.val : ℝ)) ∧
      (Selected.lower X < (q.val : ℝ) →
        (q.val : ℝ) ≤ X ^ (1 / 4 : ℝ) / (1 + (Real.log X)⁻¹ ^ 2) → P X q))
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      δ ≤ |inertiaCount ({p} ∪ T) C (fun q => P X q ∧ MarkedData.width E p q = d)
        φ.val / scale X - 19 * rate E p n d / 20|)) atTop (𝓝 0) := by
  rw [← scale_eq]
  refine marked_test_frequency p T hp hG (fun q => MarkedData.width E p q = d) P hC ?_ δ hd
  intro c hc
  rw [inertia_profile]
  refine Selected.frequency hc P (fun _ _ => Finset.filter_subset _ _) selected_iff hP ?_
  intro ε he
  rw [scale_eq]
  exact selected_count E p ({p} ∪ T) hC order d he

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.selected_iff
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.marked_selected_count
