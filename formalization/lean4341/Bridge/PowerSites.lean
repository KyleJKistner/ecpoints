import Bridge.PowerPositive
import Bridge.NorthBasis

/-!
# Higher local sites reduced to a single finite pairing input

The ordinary residual action identifies every quiet place. At active
places the local chart is unconditional. Its finite-level orthogonality
is the remaining hypothesis, imposed only at the requested precision.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 175000
namespace ECPoints.Global.NorthBridge.Higher

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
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


theorem reduction (g : R) :
    reduce (A₀) (C).ρ g = (actionColumns (D₀).action (D₀).basis g).map PadicInt.toZMod := by
  apply Matrix.ext
  intro i j
  change (C).ρ ((C).u ^ (-(χ (Additive.ofMul g))).val *
      (f) (actionColumns (D₀).action (D₀).basis g i j)) = _
  rw [map_mul,map_pow,(C).u_one,one_pow,one_mul,residue_f (C) (D₀) (f)]
  rfl

theorem residual :
    Frame.action (A₀) (C).ρ = NorthBridge.action E p (allowed_good E p hp good) := by
  let C₁ := (Coef.prime p.val).C
  let f₁ := TateData.coefficient (D₀) C₁ (Coef.prime p.val).complete
  rw [← signed_eq E p hp good C₁ f₁ 0]
  apply MonoidHom.ext
  intro g
  change (1 : ZMod p) • differential (reduce (A₀) (C).ρ g) =
    (1 : ZMod p) • differential (reduce (baseline C₁ 0 (baseMatrices (D₀).action (D₀).basis f₁)) C₁.ρ g)
  rw [reduction,Transport.reduction]

theorem local_rep (q : Nat.Primes) :
    (Frame.action (A₀) (C).ρ).comp (Prime.loc point s q) = Curve.localRep E p q := by
  rw [residual,action_prime]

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

omit [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
theorem quiet_no_fixed (v : s) (h : Quiet E p v.val)
    (x : Two → ZMod p) (hx : ∀ j, Frame.action (A₀) (C).ρ ((B₀).loc v j) x = x) : x = 0 := by
  change ∀ j, (Frame.action (A₀) (C).ρ).comp (Prime.loc point s v.val) j x = x at hx
  rw [local_rep] at hx
  exact h.fixed x (hx _)


def PairAt (m : ℕ) (q : Nat.Primes) : Prop :=
  letI := M₀
  FiniteChart.At (((X₀) q).place (D) (u) (A₀) (ρ₀)).localTower (form K.A)
    ((d₀).comp (Prime.loc point s q)) m ((C).fJ m)

def quietSite (v : s) (hv : v ∈ quiet) (h : Quiet E p v.val) :
    letI := M₀
    PowerSite (C) hm (A₀) (ν ψ) (d₀) (Q₀) (G₀) (D) (u) (ρ₀) v
      (if v.val.val = p.val then 1 else 0) := by
  letI := M₀
  rw [ite_eq_right (show v.val.val ≠ p.val from fun e => h.away (Subtype.ext e))]
  exact PrimePowerSwitch.zero_site (C) hm (A₀) (ν ψ) (d₀) (Q₀) (G₀) (D) (u) (ρ₀) v
    (quiet_base E p a hp good K χ lc M quiet m ψ lcψ fixed v hv)
    (quiet_residual E p a hp good K χ lc M quiet v hv)
    (quiet_no_fixed E p a hp good K χ M v h)

def computedSites (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
    (pair : ∀ v ∉ quiet, PairAt E p a hp good K χ lc m v.val) :
    letI := M₀
    ∀ v : s, PowerSite (C) hm (A₀) (ν ψ) (d₀) (Q₀) (G₀) (D) (u) (ρ₀) v
      (if v.val.val = p.val then 1 else 0) := by
  letI := M₀
  intro v
  by_cases hv : v ∈ quiet
  · exact quietSite E p a hp good K χ lc M quiet ψ lcψ fixed hm v hv (hquiet v hv)
  · exact PowerLocal.site (C) hm (A₀) (ν ψ) (d₀) (Q₀) (G₀) (D) (u) (ρ₀) v ((X₀) v.val)
      (fixed v hv) (pair v hv)
      (active_base E p a hp good K χ lc M quiet m ψ lcψ fixed v hv)
      (active_residual E p a hp good K χ lc M quiet v hv)

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.residual
#print axioms ECPoints.Global.NorthBridge.Higher.computedSites
