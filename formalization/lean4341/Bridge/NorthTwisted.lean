import Bridge.NorthConditions
import Bridge.NorthBasis
import Bridge.ProcyclicChart
import Bridge.TupleCharacter

/-!
# The twisted residual Selmer group on the full absolute group

The local tests use the signed shift on tuples at every rational prime.
The global subgroup is independent of the support used for descent.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 150000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.PadicChart
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Topology

open ECPoints.Curve ECPoints.Local.Points
open Boundary ResidualRows ContinuousFibre
open scoped ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "k" => ZMod p
local notation "ξ" => localChar p χ

def absolute : Additive North.GQ →+ Fin p.val := χ.comp (MonoidHom.toAdditive (π s))

def tupleSel (α : Additive North.GQ →+ Fin p.val) : Submodule k (residualH1 E p) :=
  withConditions E p fun q =>
    Twist.space E p q (α.comp (MonoidHom.toAdditive (North.loc q)))

theorem tupleSel_zero : tupleSel E p 0 = residualSel E p := by
  change (⨅ q, (Twist.space E p q 0).comap (restrictAt E p q)) = _
  simp only [Twist.trivial_space,residualSel]

def localTest (q : Nat.Primes) := Twist.space E p q ((ξ) q)

theorem tupleSel_eq : tupleSel E p (absolute p χ) = withConditions E p (localTest E p χ) := by
  unfold tupleSel localTest
  congr 1
  funext q
  congr 1
  apply AddMonoidHom.ext
  intro j
  exact congrArg (fun g => χ (.ofMul g)) (loc_square s q j.toMul)

theorem outside_character (q : Nat.Primes) (hq : q ∉ s) :
    ¬ Twist.Ramifies p q ((ξ) q) := by
  rintro ⟨j,hj,ne⟩
  apply ne
  change χ (.ofMul (Prime.loc point s q j)) = 0
  rw [← loc_square s q,π_inertia q hq j hj]
  exact map_zero χ

include hp good lc in
theorem outside_test (q : Nat.Primes) (hq : q ∉ s) :
    localTest E p χ q = unramifiedAt E p q :=
  Twist.good_unramified E p q ((ξ) q) (localChar_lc p χ lc q)
    (fun h => hq (h.symm ▸ hp)) (good q hq) (outside_character p χ q hq)

include lc in
theorem local_half (q : Nat.Primes) (odd : 2 < p.val) :
    Module.finrank k (classesAt E p q) = 2 * Module.finrank k (localTest E p χ q) :=
  Twist.half E p q ((ξ) q) (localChar_lc p χ lc q) odd

variable (M : Prime.Marks s)
  {μ : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  (G : Diagram (Prime.sites point M) μ (𝓝) (fun _ => 𝓝))
  (eq : μ = NorthBridge.action E p (allowed_good E p hp good))
  (agree : ∀ v, realizesAt E p M (localTest E p χ) G v)

def twistedEquiv : GlobalSelmer G ≃ₗ[k] tupleSel E p (absolute p χ) :=
  (conditionsEquiv E p (allowed_good E p hp good) M (localTest E p χ) G
    eq agree (outside_test E p hp good χ lc)).trans
    (LinearEquiv.ofEq _ _ (tupleSel_eq E p χ).symm)

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.tupleSel_zero
#print axioms ECPoints.Global.NorthBridge.Signed.twistedEquiv
