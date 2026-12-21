import Bridge.PowerSilence
import Bridge.SignedLang

/-!
# Frobenius on higher primitive tuples

The coefficient tower gives p-primary coordinates with finite
π-kernels. At an omitted prime the local rational-point lattice
makes the fixed subgroup finite. This gives Frobenius divisibility
and the vanishing test on inertia.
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

theorem finite_kernel (n : ℕ) :
    {x : V₀ | (C).π ^ n • x = 0}.Finite := by
  let Z := torsionSequence (c₀) (Frame.level (A₀) ((C).fJ n) ((C).onto n) ((C).ker n))
  exact (Set.finite_range Z.i).subset (fun x hx => (Z.exactness x).mp hx)

theorem local_primary (x : V₀) : ∃ n : ℕ, p.val ^ n • (ι₀) x.val = 0 := by
  obtain ⟨n,hn⟩ := ((b₀) x).property
  rw [← primary_local E p a hp good K χ lc q x]
  exact ⟨n,(map_nsmul (RelativeTwist.atPlace (B) E q) _ _).symm.trans
    ((congrArg (RelativeTwist.atPlace (B) E q) hn).trans (map_zero _))⟩

include lcψ in
theorem finite_invariants : {x : V₀ | ∀ g, (μ) g x = x}.Finite := by
  let L := PowerLocal.lattice E p q a (ξ)
    (localChar_lc p a (η₀) (total_cont p a χ lc ψ e lcψ) q)
  apply Set.Finite.of_finite_image («f» := (i₀).i) _ (i₀).injective.injOn
  apply (L.finite_primary.image (rational (U)).subtype).subset
  rintro _ ⟨x,hx,rfl⟩
  have fixed : (i₀).i x ∈ rational (U) :=
    fun g => ((i₀).act g x).symm.trans (congrArg (i₀).i (hx g))
  obtain ⟨n,hn⟩ := local_primary E p a hp good K χ lc q x
  exact ⟨⟨_,fixed⟩,⟨n,Subtype.ext hn⟩,rfl⟩

theorem omitted_action (hq : q ∉ s) (g : North.GLoc q) (hg : g ∈ North.inertia q)
    (x : V₀) : (μ) g x = x := by
  change (H₀) ((j) g) x = x
  rw [Signed.omitted_loc q hq g hg,map_one]
  rfl

include lcψ in
theorem local_orbits : GlobalTorsion.Orbits (μ) (𝓝) := by
  intro y g
  have cont := (Prime.continuous_loc NorthBridge.point s q).continuousAt (x := g)
  exact cont.eventually ((Δ).continuous (character (C).root e)
    (Signed.switch_lc ψ lcψ) y ((j) g))

include lcψ in
theorem omitted_zero (hq : q ∉ s) (z : cycles (μ) (𝓝)) :
    (∀ i ∈ North.inertia q, z.val i = 0) ↔ (boundaries _ _).mkQ z = 0 :=
  TowerTests.vanishes_iff (primary (c₀)) (primary_divide (c₀))
    (finite_kernel E p a hp good K χ lc)
    (Curve.north_generates q) (omitted_action E p a hp good K χ lc ψ e m q hq)
    (local_orbits E p a hp good K χ lc ψ e m q lcψ)
    (finite_invariants E p a hp good K χ lc ψ e m q lcψ) z

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.finite_invariants
#print axioms ECPoints.Global.NorthBridge.Higher.omitted_zero
