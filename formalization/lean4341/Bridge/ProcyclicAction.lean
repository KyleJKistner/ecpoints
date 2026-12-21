import Bridge.ProcyclicChart

/-!
# Continuity of the signed finite matrices

A finite intersection of the orbit neighbourhoods of the two columns
suffices. Neither a topology on the coefficient ring nor a separate
continuity hypothesis on a chosen integral frame is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 150000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Normalize

section General
variable {Γ J R V : Type*} [Group Γ] [CommRing J] [CommRing R] [AddCommGroup V]
  {N : Γ → Filter Γ} {L : Γ →* AddMonoid.End V} {a : Γ →* Matrix Two Two J}
  {π : J} (W : Tower π (integral a) N L) (m : ℕ) (f : J →+* R)

include W in
theorem tower_reduce_lc (ker : ∀ x, f x = 0 ↔ π ^ m ∣ x) :
    LC₁ N (reduce a f) := by
  intro g
  have h : ∀ᶠ y in N g, ∀ i : Two, L y (W.t m (Pi.single i 1)) =
      L g (W.t m (Pi.single i 1)) := eventually_all.mpr fun i => W.orbit _ g
  filter_upwards [h] with y hy
  apply Matrix.ext
  intro i j
  have z := hy j
  rw [← W.act,← W.act,← sub_eq_zero,← map_sub,W.kernel] at z
  obtain ⟨t,ht⟩ := z
  change (1 : J) • (a y *ᵥ Pi.single j 1) - (1 : J) • (a g *ᵥ Pi.single j 1) =
    π ^ m • t at ht
  rw [one_smul,one_smul,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at ht
  change f (a y i j) = f (a g i j)
  rw [← sub_eq_zero,← map_sub,ker]
  exact ⟨t i,congrFun ht i⟩

theorem reduced_action_lc (lc : LC₁ N (reduce a f)) :
    LC₁ N (Frame.action a f) := by
  intro g
  filter_upwards [lc g] with h eq
  change (1 : R) • differential (reduce a f h) = (1 : R) • differential (reduce a f g)
  rw [eq]

theorem switch_lc {ι : Type*} [Finite ι] {p : ℕ} [NeZero p]
    (ψ : ι → Additive Γ →+ Fin p) (lcψ : ∀ i, LC₁ N (fun g => ψ i (.ofMul g))) :
    LC₁ N (ν ψ) := by
  intro g
  have h : ∀ᶠ y in N g, ∀ i, ψ i (.ofMul y) = ψ i (.ofMul g) :=
    eventually_all.mpr fun i => lcψ i g
  filter_upwards [h] with y hy
  apply Multiplicative.toAdd.injective
  exact funext fun i => congrArg Neg.neg (hy i)

end General

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "D" => data E p hp good C complete χ lc
local notation "u" => frame E p hp good C complete χ lc
local notation "A₀" => matrix E p hp good C complete χ
local notation "ρ₀" => act E p hp good C complete χ lc

include lc in
theorem reduce_lc (m : ℕ) : LC₁ (𝓝) (reduce (A₀) (C.fJ m)) := by
  let := tupleModule C (D₀).prime (P)
  exact tower_reduce_lc ((D).frameAt (u) (A₀) (ρ₀)) m (C.fJ m) (C.ker m)

include lc in
theorem residual_lc : LC₁ (𝓝) (Frame.action (A₀) C.ρ) := by
  let := tupleModule C (D₀).prime (P)
  exact reduced_action_lc C.ρ (tower_reduce_lc ((D).frameAt (u) (A₀) (ρ₀)) 1 C.ρ
    (fun x => by rw [pow_one]; exact C.kernel x))

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.tower_reduce_lc
#print axioms ECPoints.Global.NorthBridge.Signed.reduce_lc
#print axioms ECPoints.Global.NorthBridge.Signed.residual_lc
#print axioms ECPoints.Global.NorthBridge.Signed.switch_lc
