import Bridge.CommonHistoryIdealScreen

/-!
# Scalar prime ideal counts for the bare residual observation
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.PairSchedule.Bare
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic hiding Frob


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)
open ECPoints.PowerLocal.Replacement
open ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Curve
open ECPoints.PowerLocal.Box
open scoped Topology

open ECPoints.PowerLocal ECPoints.Conductor
open ECPoints.Global.NorthBridge (Frob)
open ECPoints.Global.NorthBridge
open FrobeniusAverage
open Marking Packet ECPoints.Statement
open ECPoints.Curve.Sampling
open ECPoints.PowerLocal.Replacement
open Module IntermediateField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (B : Finset Nat.Primes) (hk : k ≤ n)
    (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)

local notation "Ψ" => Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B
local notation "M₀" => Kummer.linearField E p n
local notation "Z₀" => freeze (p := p) (k := k) B z
local notation "L₀" => MonoidHom.rangeRestrict (special E p n)
local notation "V₀" => MonoidHom.prod (L₀) Ψ
local notation "π₀" => MonoidHom.rangeRestrict (V₀)

local notation "test₀" => Bare.event E p n k B hk z
variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))} (T : InertiaType ℓ C n k)
    (base : Finset Nat.Primes) (hp : p ∈ base) (hb : B ⊆ base)
    (rep : (ZMod (p.val ^ (n+1)))ˣ → North.GQ)
    (sec : ∀ u, Record.level p n (rep u) = u) (x y : ℝ)
local notation "A₀" => marks (window x y base) Frob (BaseGal p n) rep (π₀) test₀
local notation "Ω₀" => slot E p k ℓ C B z base x y

open ECPoints.Exclusion ECPoints.PowerLocal
open NumberField ECPoints.Exclusion.PrimeIdeals
variable {D : ℕ} {W : IdealLaw D}
    {S : Finset Nat.Primes} {hD : 2 ≤ D} {g d₀ : ℕ} {c X : ℝ}
    (bad : ∀ v, IsBadPrime E p v → v ∈ S)
    (ready : IdealReady W S hD g d₀ c E p X)
    {P : ℕ} (safe : Exclusion.Pair.clear (W.family S hD) Limits.threshold X P)
    (cover : ∀ v ∈ B, v ∈ S ∨ v.val ∣ P)
    (hn : n < g) (hcap : fieldCap p g d₀ ≤ D)
    (hd : Nat.card (LinearImage E p n) ≤ d₀)

include odd hk bad ready safe cover hn hcap hd in
theorem ideal_endpoint {t : ℝ} (ht : Selected.lower X ≤ t)
    (u : Nat.Primes → ℕ)
    [NumberField (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    [IsGalois ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))] :
    ∀ R : Gal((Mode.field p (k+1) B u (M₀))/ℚ) → Prop, Stable R → Generators R →
      PrimeError (Mode.field p (k+1) B u (M₀)) R t (W.error S t) := by
  have h : Pivot.degreeCap E p k n ≤ D := by
    rw [Pivot.degreeCap,linear_degree]
    exact (modeCap_le hn hk hd).trans hcap
  have h' := (Pivot.degree_le E p k n B hk u).trans h
  apply ready.screened n hn P safe.1 safe.2.1 safe.2.2 t ht _ h'
    (fun _ => Pivot.absolute_quadratic E p k n B hk u odd)
  intro J _ le
  apply Discriminant.subfield S J _ (inclusion le) h'
  intro v hv hn
  obtain ⟨ne,hg⟩ := Pivot.covers_good E p (fun h => hv (bad v h))
  exact Pivot.mode_unram E p k n B u ne hg (fun h => hn ((cover _ h).resolve_left hv))

include odd hk bad ready safe cover hn hcap hd T hp hb sec in
theorem ideal_count (incl : S ⊆ base) (lo : Selected.lower X ≤ x) (hxy : x ≤ y) :
    |((Ω₀).card:ℝ) - (primeMass y - primeMass x)*portionOf (test₀)| ≤
      Packet.windowError p n base (W.error S x) (W.error S y) := by
  let _ : NumberField (M₀) := (Replacement.Split.lower_galois E p n).1
  let _ : IsGalois ℚ (M₀) := (Replacement.Split.lower_galois E p n).2
  have un (q : Nat.Primes) (out : q ∉ base) : Unram (M₀) q := by
    obtain ⟨ne,hg⟩ := Pivot.covers_good E p (fun h => out (incl (bad q h)))
    exact Pivot.linear_unram E p n ne hg
  rw [← card_trials E p n k B hk z T base hp hb rep sec x y]
  exact rational_count_error p n (k+1) (Nat.succ_le_succ hk) B (M₀) (Kummer.linear_le E p n)
    (L₀) (cutoff E p n) (Sampling.Quiet E p n) (conj E p n)
    (fun x y δ i m _ hr hb => quiet_generators E p n (L₀) (Sampling.Quiet E p n)
      (quiet_iff E p n) x y δ i m hr hb) Z₀ rep sec base hp hb un hxy
    (ideal_endpoint E p n k B hk odd bad ready safe cover hn hcap hd lo)
    (ideal_endpoint E p n k B hk odd bad ready safe cover hn hcap hd (lo.trans hxy))

local notation "H" => Intervals.a
local notation "J" => Intervals.b


include odd hi hk bad ready safe hn hcap hd T in
theorem ideal_physical (avoid : Finset Nat.Primes) (hs : S ⊆ avoid) (ha : B ⊆ avoid)
    (support : ∀ v ∈ avoid, v ∈ S ∨ v.val ∣ P)
    {i : ℕ} (enough : Tame.Thin.enough X i)
    (small : (B.card:ℝ) ≤ Real.log (Real.log X) ^ 2 + c) :
    let wins := slot E p k ℓ C B z avoid (H X i) (J X i)
    0 < (wins.card:ℝ) ∧
      ((slot E p k ℓ C B z base (H X i) (J X i)).card:ℝ) ≤
        2*(d₀:ℝ)*(wins.card:ℝ) := by
  have h₀ := TrialBudget.size X i
  have h₁ := TrialBudget.width X i
  choose r sec using level_onto p n
  have hcov (v : Nat.Primes) (hv : v ∈ B) := support v (ha hv)
  have hpa := hs (bad p (.inl rfl))
  have he := ideal_count E p n k B hk z odd T avoid hpa ha r sec (H X i) (J X i)
    bad ready safe hcov hn hcap hd hs h₀ h₁
  have e : (avoid.card:ℝ) ≤ TrialBudget.charge S * Real.log X :=
    TrialBudget.exposed S ready.large _ safe.1 safe.2.1 support
  obtain ⟨hm,hg⟩ := ready.fits i n k B avoid enough hn hk small e
  have hl := lower E p n k B hk z odd hi hd
  let loss : ℝ := Nat.totient (p.val ^ (n+1)) * (avoid.card:ℝ)
  have hloss : 0 ≤ loss := by dsimp [loss]; positivity
  have hN : 0 < ((p.val:ℝ)^(k+1))^B.card := by
    have := p.property.pos
    positivity
  have hD' : (1:ℝ) ≤ d₀ := by
    exact_mod_cast Nat.le_trans (Nat.card_pos (α := LinearImage E p n)) hd
  have ht : 0 ≤ portionOf (test₀) := by unfold portionOf; positivity
  have upper := Packet.slot_upper (E := E) T B z base (H X i) (J X i) avoid
  have he' : |(((slot E p k ℓ C B z avoid (H X i) (J X i)).card:ℝ)+loss) -
      (primeMass (J X i)-primeMass (H X i))*portionOf (test₀)| ≤
        Packet.grossError p n avoid (W.error S (H X i)) (W.error S (J X i)) := by
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add he (abs_of_nonneg hloss).le)
  obtain ⟨pos,hpos⟩ := margin hm ((abs_nonneg _).trans he') hD' hN hg hl
    (le_mul_of_one_le_left ht hD') he' (he.trans (le_add_of_nonneg_right hloss))
  have upper' := Nat.cast_le (α := ℝ) |>.mpr upper
  push_cast at upper'
  exact ⟨pos,upper'.trans hpos⟩
#print axioms ideal_physical

end ECPoints.Conductor.HaarFinite.PairSchedule.Bare
