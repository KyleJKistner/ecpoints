import Bridge.PowerLang
import Bridge.SignedOmitted

/-!
# Omitted inertia is exactly the geometric Kummer test

A principal cocycle on the relative tuples is zero on inertia
coordinatewise by good reduction and inertial division. The converse
uses the primary action and the Frobenius criterion.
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

variable (q : Nat.Primes)
local notation "j" => Prime.loc NorthBridge.point s q
local notation "ξ" => localChar p a (η₀) q
local notation "U" => RelativeTwist.action (B) (Curve.localAction E q) (ξ)
local notation "ι₀" => localization E p a q s
local notation "μ" => MonoidHom.comp (H₀) (j)

local notation "i₀" => towerEmbedding E p a hp good K χ lc ψ e m q
variable (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))

theorem principal_inertia (hq : q ∉ s) (z : cycles (μ) (𝓝))
    (hz : Principal (U) (fun g => (ι₀) (z.val g).val)) :
    ∀ i ∈ North.inertia q, z.val i = 0 := by
  obtain ⟨y,hy⟩ := hz
  intro i hi
  have h0 : (ξ) (.ofMul i) = 0 := by
    change total χ ψ e (.ofMul ((j) i)) = 0
    rw [Signed.omitted_loc q hq i hi]
    exact map_zero _
  have hne : q ≠ p := fun h => hq (h.symm ▸ hp)
  let w := (ι₀) (z.val i).val
  obtain ⟨n,hn⟩ := local_primary E p a hp good K χ lc q (z.val i)
  have he : (U) i y - y = w := congrFun hy i
  apply (i₀).injective
  rw [map_zero]
  change w = 0
  apply Subtype.ext
  funext t
  have hm : Curve.localAction E q i (y.val t) - y.val t = w.val t := by
    have h := congrArg (fun a => a.val t) he
    change ((U) i y).val t - y.val t = w.val t at h
    rwa [RelativeTwist.action_apply,h0,sub_zero] at h
  have fix : Curve.localAction E q i (p.val ^ n • y.val t) = p.val ^ n • y.val t := by
    rw [map_nsmul,← sub_eq_zero,← smul_sub,hm]
    exact congrArg (fun a => a.val t) hn
  rw [← hm,Curve.local_inertial_division E q (good q hq) _
    (Curve.residue_characteristic p hne n) i hi _ fix,sub_self]
  rfl

include lcψ in
theorem omitted_principal (hq : q ∉ s) (z : cycles (μ) (𝓝)) :
    (∀ i ∈ North.inertia q, z.val i = 0) ↔
      Principal (U) (fun g => (ι₀) (z.val g).val) := by
  refine ⟨?_,principal_inertia E p a hp good K χ lc ψ e m q hq z⟩
  intro hz
  obtain ⟨x,hx⟩ := (class_zero z).mp
    ((omitted_zero E p a hp good K χ lc ψ e m q lcψ hq z).mp hz)
  refine ⟨(i₀).i x,?_⟩
  change delta (U) ((i₀).i x) = (i₀).i ∘ z.val
  rw [← hx]
  funext g
  exact (congrArg (· - (i₀).i x) ((i₀).act g x).symm).trans
    (map_sub (i₀).i ((μ) g x) x).symm


include lcψ in
theorem omitted_mem (hq : q ∉ s) (z : cycles ((H₀).comp (π s)) (𝓝)) :
    AllPlaces.onSubgroup ((H₀).comp (π s)) (𝓝) (discarded s ⟨q,hq⟩)
      ((boundaries ((H₀).comp (π s)) (𝓝)).mkQ z) = 0 ↔
      Principal (U) (fun g => (ι₀) (z.val (North.loc q g)).val) :=
  (Signed.discarded_test q (H₀) hq z).trans
    (omitted_principal E p a hp good K χ lc ψ e m q lcψ hq (Signed.atPrimeCycle q (H₀) z))


end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.principal_inertia
#print axioms ECPoints.Global.NorthBridge.Higher.omitted_mem
