import Bridge.CommonHistoryBareCount

/-!
# Screened mode bounds for the bare residual observation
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
open NumberField
variable {D : ℕ} {W : RationalLaw D}
    {S : Finset Nat.Primes} {hD : 2 ≤ D} {g d₀ : ℕ} {c X : ℝ}
    (bad : ∀ v, IsBadPrime E p v → v ∈ S)
    (ready : IntervalReady W S hD g d₀ c E p X)
    {P : ℕ} (safe : Exclusion.Pair.clear (W.family S hD) Limits.threshold X P)
    (cover : ∀ v ∈ B, v ∈ S ∨ v.val ∣ P)
    (hn : n < g) (hcap : fieldCap p g d₀ ≤ D)
    (hd : Nat.card (LinearImage E p n) ≤ d₀)

include odd hk bad ready safe cover hn hcap hd in
theorem endpoint {t : ℝ} (ht : Selected.lower X ≤ t)
    (u : Nat.Primes → ℕ)
    [NumberField (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    [IsGalois ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))] :
    ∀ R : Gal((Mode.field p (k+1) B u (M₀))/ℚ) → Prop, Stable R →
      PrimeError (Mode.field p (k+1) B u (M₀)) R t (W.error t) := by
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
theorem count (incl : S ⊆ base) (lo : Selected.lower X ≤ x) (hxy : x ≤ y) :
    |((Ω₀).card:ℝ) - (primeMass y - primeMass x)*portionOf (test₀)| ≤
      Packet.windowError p n base (W.error x) (W.error y) := by
  let _ : NumberField (M₀) := (Replacement.Split.lower_galois E p n).1
  let _ : IsGalois ℚ (M₀) := (Replacement.Split.lower_galois E p n).2
  have un (q : Nat.Primes) (out : q ∉ base) : Unram (M₀) q := by
    obtain ⟨ne,hg⟩ := Pivot.covers_good E p (fun h => out (incl (bad q h)))
    exact Pivot.linear_unram E p n ne hg
  rw [← card_trials E p n k B hk z T base hp hb rep sec x y]
  exact count_error p n (k+1) (Nat.succ_le_succ hk) B (M₀) (Kummer.linear_le E p n)
    (L₀) (cutoff E p n) (Sampling.Quiet E p n) (conj E p n) Z₀ rep sec base hp hb un hxy
    (endpoint E p n k B hk odd bad ready safe cover hn hcap hd lo)
    (endpoint E p n k B hk odd bad ready safe cover hn hcap hd (lo.trans hxy))

#print axioms count

end ECPoints.Conductor.HaarFinite.PairSchedule.Bare
