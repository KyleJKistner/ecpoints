import Bridge.PowerReplacementSparseMode
import Bridge.PowerThinFields

/-!
# Fields actually tested in the coprime branch

There are two sources. The rank comparison on a sufficiently populated
interval uses the fixed lower field and a candidate field. The silent-site
character calculation uses the cyclotomic field, an individual radical
extension of it and its compositum with the lower field. Only the identity
class is tested. In particular arbitrary conjugacy classes in fields of the
same degree and conductor support are not part of this input.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 135000
namespace ECPoints.PowerLocal.Replacement.Split
open Filter
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Conductor.HaarFinite ECPoints.Exclusion
open Module NumberField Selmer.Support
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (g : ℕ) {U : Type*} {good : ℕ → Prop}
    (F : BadFields U good) (cutoff : ℝ → ℕ)
    (hb : ∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ T : PrimeSet))
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)
    {n P i : ℕ} {L : IntermediateField ℚ QB} {c K X : ℝ}
local notation "S₀" => (Singleton.singleton p ∪ T : PrimeSet)
local notation "D₀" => commonDegree E p g

def Tested (n P i : ℕ) (X : ℝ) (L : IntermediateField ℚ QB) : Prop :=
  (Tame.Thin.enough X i ∧ (L = lower E p n ∨ Candidate E p n (S₀) P L)) ∨
    ∃ k ≤ n, ∃ B : PrimeSet, (∀ q ∈ B, q ∉ (S₀) ∧ 0 < MarkedData.width E p q) ∧
      (B.card : ℝ) ≤ scale X ^ 2 ∧ P = ∏ q ∈ B, q.val ∧
      ∃ u : Nat.Primes → ℕ, L = cut (level p n) ∨
        L = Mode.field p (k+1) B u (cut (level p n)) ∨
        L = Mode.field p (k+1) B u (Kummer.linearField E p n)

/-- Required only at endpoints and with the support screen already applied. -/
def IdentityEstimate (c K X : ℝ) : Prop :=
  ∀ n : ℕ, p.val^(n+1) ≤ g →
  ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X → ¬ hit F (cutoff X) P →
  ∀ i ∈ Intervals.indices X, ∀ t ∈ ({Intervals.a X i, Intervals.b X i} : Finset ℝ),
  ∀ L : IntermediateField ℚ QB, ∀ [NumberField L] [IsGalois ℚ L],
    Tested E p T n P i X L →
    PrimeError L (fun z => z = 1) t (K * Tame.Thin.allowance c X t - (S₀).card)

include hb odd hi in
theorem Tested.hypotheses (hn : p.val^(n+1) ≤ g) (h : Tested E p T n P i X L) :
    NumberField L ∧ IsGalois ℚ L ∧ finrank ℚ L ≤ (D₀) ∧
    (∀ J : IntermediateField ℚ QB, J ≤ L → finrank ℚ J = 2 → J ≤ lower E p n) ∧
    (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ L →
      Discriminant.radical (S₀) J ∣ P ∧
      (discr J).natAbs ≤ ((D₀).factorial * ∏ q ∈ (S₀), q.val)^(D₀) *
        (Discriminant.radical (S₀) J)^(D₀)) := by
  have deg := common_degree E p n odd hi hn
  rcases h with ⟨_,ha⟩ | ⟨k,hk,B,_,_,rfl,u,hu⟩
  · exact split_hypotheses E p n (S₀) hb odd deg.2.1 ha
  have hd' := deg.2.2 k hk
  have hp : ∀ q ∈ B, q.val ∣ ∏ v ∈ B, v.val := fun _ hq => Finset.dvd_prod_of_mem _ hq
  have hle : L ≤ Mode.field p (k+1) B u (Kummer.linearField E p n) := by
    rcases hu with rfl | rfl | rfl
    · exact Pivot.progression_le E p k n B u
    · exact Pivot.radical_le E p k n B u
    · exact le_rfl
  have instances : NumberField L ∧ IsGalois ℚ L := by
    rcases hu with rfl | rfl | rfl
    · exact ⟨Pivot.progress_number p n,(cut_galois _ (level_lc p n)).2⟩
    · exact ⟨Pivot.radical_number p k n B u,Pivot.radical_galois p k n B hk u⟩
    · exact ⟨Pivot.mode_number E p k n B u,Pivot.mode_galois E p k n B hk u⟩
  exact ⟨instances.1, instances.2, (Pivot.subfield_bound E p k n B hk u hle).trans hd',
    fun _ hj => Pivot.absolute_quadratic E p k n B hk u odd (hj.trans hle),
    fun _ _ hj => Pivot.mode_support E p k n B hk u (S₀) hb hp hd' (hj.trans hle)⟩

include hb odd hi in
theorem identity_of_estimate (hx : 1 < X) (h : estimate E p T g F cutoff c K X) :
    IdentityEstimate E p T g F cutoff c K X := by
  intro n hn P hp hu safe i hi' t ht L _ _ hL
  obtain ⟨_,hl,ht'⟩ := segment hx hi' ht
  obtain ⟨err,he,hc⟩ := h n hn P hp hu safe t hl ht'
  obtain ⟨_,_,deg,hq,hs⟩ := Tested.hypotheses E p T g hb odd hi hn hL
  exact le_trans (hc L deg hq hs _ (identity_stable L)) (le_sub_iff_add_le.mpr he)

end ECPoints.PowerLocal.Replacement.Split

#print axioms ECPoints.PowerLocal.Replacement.Split.Tested.hypotheses
#print axioms ECPoints.PowerLocal.Replacement.Split.identity_of_estimate
