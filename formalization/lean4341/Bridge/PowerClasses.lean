import Bridge.PowerAction

/-!
# Comparing the absolute cohomology groups

Restriction of scalars to ℤ identifies the classes on the two
primary groups. This equivalence respects the rotation and all
rational local tests.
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


open OAI.NumberTheory.RankCircuits.XL
open ECPoints.RelativeTwist (kernel Tuples translate toTuple primitiveEquiv)
open Tower FibreSubgroup
open scoped Fin.CommRing ECPoints.Tate

local notation "B" => kernel (pow_succ p.val a)
local notation "T₀" => RelativeTwist.torsion (B) E p
local notation "I" => Iff.mpr (Nat.irreducible_iff_nat_prime p.val) p.property

local notation "W₀" => signedTower E p a hp good K χ lc
local notation "c₀" => signedCompatible E p a hp good K χ lc
local notation "V₀" => signedGroup E p a hp good K χ lc
local notation "b₀" => primaryEquiv E p a hp good K χ lc

variable {ι : Type} [Fintype ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin (p.val^(a+1)))
  (e : ι → Fin (p.val^(a+1))) (m : ℕ)

local notation "η₀" => total χ ψ e
local notation "A₁" => atLevel (C) (A₀) (ν ψ) m
local notation "A₂" => atResidue (C) (A₀)
local notation "Δ" => geometricLayers (c₀) (A₁) (A₂)

local notation "H₀" => switched E p a hp good K χ lc ψ e m
local notation "ξ₀" => pulled p a χ ψ e
local notation "H₁" => MonoidHom.comp (H₀) (π s)
local notation "H₂" => RelativeTwist.rep (B) E p (ξ₀)

local notation "ξ₁" => RelativeTwist.sel (B) E p (ξ₀)
local notation "h" => switched_absolute E p a hp good K χ lc ψ e m
open ECPoints.RelativeTwist.Transport

def absoluteClasses : H1 (H₁) (𝓝) ≃+ H1 (H₂) (𝓝) :=
  classes (H₁) (H₂) (b₀) (h) (𝓝)

local notation "j₀" => absoluteClasses E p a hp good K χ lc ψ e m

theorem geometric_tests (z : cycles (H₁) (𝓝)) :
    (j₀) ((boundaries (H₁) (𝓝)).mkQ z) ∈ (ξ₁) ↔
      ∀ q : Nat.Primes,
        Principal (RelativeTwist.action (B) (Curve.localAction E q) (localChar p a (η₀) q))
          (fun g => localization E p a q s (z.val (North.loc q g)).val) := by
  refine (RelativeTwist.mem_sel (B) E p (ξ₀)
    (cocycles (H₁) (H₂) (b₀) (h) (𝓝) z)).trans ?_
  apply forall_congr'
  intro q
  rw [pulled_local]
  rfl

theorem class_root (x : H1 (H₁) (𝓝)) :
    (j₀) ((C).u • x) = RelativeTwist.rotateH (B) E p (ξ₀) 1 ((j₀) x) := by
  obtain ⟨z,rfl⟩ := (boundaries (H₁) (𝓝)).mkQ_surjective x
  rw [← map_smul,absoluteClasses,classes_mk,classes_mk,RelativeTwist.rotateH_mk]
  apply congrArg
  apply Subtype.ext
  funext g
  apply Subtype.ext
  rw [RelativeTwist.rotateZ_apply,cocycles_apply,cocycles_apply]
  exact primary_rotate E p a hp good K χ lc (z.val g)

theorem h1_primary (x : H1 (H₁) (𝓝)) :
    ∃ n : ℕ, (C).π ^ n • x = 0 := by
  obtain ⟨z,rfl⟩ := (boundaries (H₁) (𝓝)).mkQ_surjective x
  obtain ⟨n,hn⟩ := Wild.bounded (PadicChart.Twist.compact North.GQ) (Tower.primary (c₀))
    z.property.1
  exact ⟨n,by rw [← map_smul,show (C).π ^ n • z = 0 from Subtype.ext (funext hn),map_zero]⟩

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.geometric_tests
#print axioms ECPoints.Global.NorthBridge.Higher.class_root
#print axioms ECPoints.Global.NorthBridge.Higher.h1_primary
