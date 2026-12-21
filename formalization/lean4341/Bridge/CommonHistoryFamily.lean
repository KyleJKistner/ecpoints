import Bridge.PowerPresent
import Bridge.PowerAt

/-!
# The arithmetic family with any chosen basis

This is the PowerFamily comparison keeping the last input of
Prime.Power.present free, so it can be fixed on the absolute group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 175000
namespace ECPoints.Global.NorthBridge.Higher

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer Selmer.ResidualRows KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame
open Selmer.SwitchRing.Frame.Arithmetic (TateData baseline ν total)
open Function Topology ECPoints.PrimePowerSwitch

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (K : Coef.Model p.val (p.val ^ (a+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (a+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "R" => GKS (supQ s)
local notation "nS" => p.val^(a+1)
local notation "N₀" => (rfl : p.val^(a+1) = p.val^(a+1))
local notation "C" => K.C
local notation "T" => Core p.val (p.val^a) (nS) (P)
local notation "M₀" => tupleOrder (C) (D₀) (N₀) K.primitive (P)
local notation "rot" => tupleOrder_spec (C) (D₀) (N₀) K.primitive
local notation "plain₀" => plain (C) (D₀) (N₀) K.primitive K.complete (rot)
local notation "f" => coefficient (D₀) (C) K.complete

local notation "D" => data E p a hp good K χ lc
local notation "A₀" => matrix E p a hp good K χ
local notation "dᵤ" => multiplier E p a hp good K
local notation "u" => frame E p a hp good K χ lc
local notation "ρ₀" => act E p a hp good K χ lc

open Filter Boundary ContinuousFibre Normalize
open scoped Classical

variable (M : Prime.Marks s)
local notation "B₀" => Prime.sites NorthBridge.point M
local notation "d₀" => multiplier E p a hp good K
local notation "X₀" => chart E p a hp good K χ lc
variable (quiet : Set s)
local notation "G₀" => diagram E p a hp good K χ lc M quiet
local notation "R₀" => chartResidual E p a hp good K χ lc M
local notation "F₀" => chartBase E p a hp good K χ lc M

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)
  {m : ℕ} (hm : 0 < m)
local notation "Q₀" => fixedDiagram E p a hp good K χ lc M quiet m ψ lcψ fixed

variable (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (odd : 2 < p.val) [Fintype s]

local notation "Y" => computedSites E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet
    (fun v _ => pair_at E p a hp good K χ lc (Subtype.val v) m hm)


variable (n : ℕ) (bound : m ≤ (p.val ^ (a+1)).totient * (n+1))

theorem basedFamily (h₀ : M.q₀ ∈ quiet) {d : ℕ}
    (b : Module.Basis (Fin d) (ZMod p) (GlobalSelmer (G₀))) :
    letI := M₀
    (p.val^a < m → Injective (specialize (ι := ι) ((C).reduced_root m))) ∧
      Prime.Power.Presented hp M n (C) hm (A₀) (ν ψ) (d₀) (Q₀) (G₀)
        (D) (u) (ρ₀) bound (l := (fun v : s => if v.val.val = p.val then 1 else 0)) (Y) odd (b) := by
  let := M₀
  have extra : 0 < (fun v : s => if v.val.val = p.val then 1 else 0) ⟨p,hp⟩ := by simp
  exact Prime.Power.present hp M n (C) hm (A₀) (ν ψ) (d₀) (Q₀) (G₀)
    (D) (u) (ρ₀) bound (hasDet E p a hp good K χ lc) (l := (fun v : s => if v.val.val = p.val then 1 else 0)) (Y) extra odd
    (det E p a hp good K bound) (silent E p a hp good K χ lc M quiet h₀) (b)

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.basedFamily
