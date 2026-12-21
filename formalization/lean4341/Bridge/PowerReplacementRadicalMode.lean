import Bridge.PowerReplacementPrimitiveMode

/-!
# The silent pivot as two ordinary counts in one mode field

Write z(g) for a single Kummer ratio. Test z(g) = 1 and z(g)^p = 1
in the same field. The two coefficients are powers of the full
inertia prime index. No error term is lost in this transformation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (S : PrimeSet) (n : ℕ) (B : PrimeSet)
local notation "R" => Reading p (k+1) B

open ECPoints.Curve.Record
variable (σ : QB →ₐ[ℚ] ℂ) (ψ : Frequency (Reading p (k+1) B))
    {u : Nat.Primes → ℕ} (rep : Represents p k B σ ψ u)
    (H : InertiaType ℓ C n k) (hk : k ≤ n)
    (pos : ∀ v ∈ B, 0 < MarkedData.width E p v)


include rep in
theorem canonical_value {q : Nat.Primes} (split : p.val^(k+1) ∣ q.val-1) (away : q ∉ B) :
    ψ (Additive.ofMul (canonical p k B split)) =
      σ (Mode.value p (k+1) B u (Frob q)) := by
  rw [rep (canonical p k B split),Mode.value]
  apply congrArg σ
  refine (Finset.prod_congr (s₁ := B.attach) (s₂ := B.attach) rfl ?_).trans
    (Finset.prod_attach B (fun v => (Frob q (Mode.root p (k+1) v) /
      Mode.root p (k+1) v) ^ u v))
  intro i _
  have ne : i.val ≠ q := fun h => away (h ▸ i.property)
  have e := root_frob split (Mode.root_pow p (k+1) i.val) ne
  change (zeta _ ^ (character split (ECPoints.Global.NorthBridge.Frob i.val)).toAdd.val) ^
      u i.val = (ECPoints.Global.NorthBridge.Frob q (Mode.root p (k+1) i.val) /
      Mode.root p (k+1) i.val) ^ u i.val
  rw [e,mul_div_cancel_right₀ _ (nonzero (Mode.root_pow p (k+1) i.val))]

def modePrimes (u : Nat.Primes → ℕ) (e : ℕ) (t : ℝ) : PrimeSet :=
  (quiet E p S n t).filter fun q => Mode.value p (k+1) B u (Frob q) ^ e = 1

theorem mode_count (u : Nat.Primes → ℕ) (e : ℕ) (t : ℝ) (c : ℂ) :
    ((modePrimes E p k S n B u e t).card : ℂ) * c =
      ∑ q ∈ quiet E p S n t,
        if Mode.value p (k+1) B u (Frob q) ^ e = 1 then c else 0 := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

include rep H hk pos in
theorem prime_mode (t : ℝ) :
    primeMode E p k ℓ S C B ψ t =
      ((modePrimes E p k S n B u 1 t).card : ℂ) * ((p.val ^ (n+1) : ℕ) : ℂ) -
      ((modePrimes E p k S n B u p.val t).card : ℂ) * ((p.val ^ n : ℕ) : ℂ) := by
  rw [sum_quiet E p k ℓ S n B H.order,mode_count,mode_count,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  obtain ⟨hm,hw⟩ := Finset.mem_filter.mp hq
  have away : q ∉ B := fun h => (pos q h).ne hw.symm
  have div : p.val ^ (n+1) ∣ q.val-1 := (Finset.mem_filter.mp hm).2.2
  have hs := canonical_sum p k ℓ n B H hk div ψ
  dsimp only at hs
  have eq : ∀ y : QB, σ y = 1 ↔ y = 1 := fun y =>
    (σ.injective.eq_iff' (map_one σ))
  rw [canonical_value p k B σ ψ rep _ away,← map_pow] at hs
  simp only [eq] at hs
  rw [pow_one]
  exact hs

theorem active_positive (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {X : ℝ} (φ : ↥(MarkedSpace G X)) :
    ∀ v ∈ activeSites E p T hp hG k ℓ φ, 0 < MarkedData.width E p v :=
  fun v hv => ((Box.mem_candidates _ _ _ v).mp hv).1

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.canonical_value
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.prime_mode
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.active_positive
