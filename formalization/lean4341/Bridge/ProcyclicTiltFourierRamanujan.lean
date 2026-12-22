import Bridge.ProcyclicTiltFourierOrient
import Bridge.PowerReplacementModeOrder

/-!
# One pair of integral coefficients for prime marks and Galois-model marks
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open Filter Finset
open scoped Topology Classical



open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 190000

variable {G : Type} [CommGroup G] [Fintype G] (p : Nat.Primes)
    (d j n : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    {C : Subgroup G} (T : PrimeSet)
    (ι : Sampling.Cyclic p (j+1) →* Sampling.Cyclic p (d+1))
    (inj : Function.Injective ι)
    (H : InertiaType π C n j) (hj : j ≤ n)
local notation "V" => Reading p (j+1) T
local notation "U" => Reading p (d+1) T

local notation "W" => Sampling.Cyclic p (n+1)
local notation "N" => p.val ^ (n+1)
local notation "D" => push p d j T ι

variable (ψ : Frequency (Reading p (d+1) T))

def pull : Frequency (Reading p (j+1) T) :=
  ψ.compAddMonoidHom (MonoidHom.toAdditive (D))

def kernel (e : ℕ) (v : Reading p (j+1) T) : Prop :=
  pull p d j T ι ψ (Additive.ofMul v) ^ e = 1

def terms (r : ℕ → Prop) : ℂ :=
  (if r 1 then ((p.val ^ (n+1) : ℕ) : ℂ) else 0) -
    (if r p.val then ((p.val ^ n : ℕ) : ℂ) else 0)

local notation "val₁" => mark p d j n T ι
local notation "f₁" => pull p d j T ι ψ
local notation "k₁" => kernel p d j T ι ψ

include hj in
theorem finite_identity (v : Reading p (j+1) T) :
    (∑ a ∈ directions p n, ψ (Additive.ofMul ((val₁) a v))) =
      terms p n (fun e => (k₁) e v) := by
  let F : W → ℂ := fun a => ψ (Additive.ofMul ((val₁) a v))
  have h : ∀ m : ℕ, F ((unit p n)^m) = F (unit p n) ^ m := by
    intro m
    unfold F
    rw [mark_pow p d j n T ι hj,mark_unit p d j n T ι hj,ofMul_pow,AddChar.map_nsmul_eq_pow]
  have hs := generator_sum (unit p n) p (unit_order p n) F h
  unfold F at hs
  rw [mark_unit p d j n T ι hj] at hs
  unfold terms kernel
  simp only [pow_one]
  exact hs

variable {q : Nat.Primes} (div : p.val ^ (n+1) ∣ q.val - 1)
    (σ : QB →ₐ[ℚ] ℂ) {u : Nat.Primes → ℕ} (rep : Represents p j T σ (pull p d j T ι ψ) u)

include inj H hj div rep in
theorem prime_identity (away : q ∉ T) :
    (∑ g ∈ generators C, phase p d π T ψ q g) =
      terms p n (fun e => Record.Mode.value p (j+1) T u (Harmonic.Frob q) ^ e = 1) := by
  obtain ⟨a,ha⟩ := canonical_mark p d j n π T ι inj H hj div
  have hd : orderOf a.val ∣ q.val-1 := by rw [H.order_eq]; exact div
  have h := generator_sum a.val p (H.order_eq a) _ (phase_pow p d π T ψ a.val hd)
  rw [a.property] at h
  have he : phase p d π T ψ q a.val = σ (Record.Mode.value p (j+1) T u (Harmonic.Frob q)) := by
    rw [phase,ha]
    exact canonical_value p j T σ (f₁) rep ((pow_dvd_pow _ (Nat.succ_le_succ hj)).trans div) away
  rw [he,← map_pow] at h
  have eq (y : QB) : σ y = 1 ↔ y = 1 := σ.injective.eq_iff' (map_one σ)
  simp only [eq] at h
  unfold terms
  simp only [pow_one]
  exact h

include hj rep in
theorem transfer (e : ℕ) (g : Record.BaseGal p n) :
    (k₁) e (decode p (j+1) T (Record.Kummer.labels p n (j+1) (Nat.succ_le_succ hj) T g)) ↔
      Record.Mode.value p (j+1) T u g.val ^ e = 1 := by
  rw [kernel,← character_value p j n T hj u σ (f₁) rep g,Record.Mode.character_eq,← map_pow]
  exact σ.injective.eq_iff' (map_one σ)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.finite_identity
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.prime_identity
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier.transfer
