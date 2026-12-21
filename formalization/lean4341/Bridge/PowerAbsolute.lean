import Bridge.PowerClasses
import Bridge.PowerRetained
import Bridge.PowerOmitted
import Bridge.ProcyclicAbsoluteDual
import Bridge.ProcyclicCycloLinear

/-!
# The archived geometric tests give the absolute Selmer group

At every specialization, the subgroup defined by retained places and
omitted inertia is linearly equivalent to the actual relative-tuple
Selmer group. The comparison respects the entire completed order.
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
  (e : ι → Fin (p.val^(a+1)))

local notation "Y" => computedSites E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet
    (fun v _ => pair_at E p a hp good K χ lc (Subtype.val v) m hm)

open OAI.NumberTheory.RankCircuits.XL
open ECPoints.RelativeTwist (kernel Tuples translate toTuple primitiveEquiv)
open Tower FibreSubgroup
open scoped Fin.CommRing ECPoints.Tate
local notation "c₀" => signedCompatible E p a hp good K χ lc
local notation "V₀" => signedGroup E p a hp good K χ lc
local notation "A₁" => atLevel (C) (A₀) (ν ψ) m
local notation "A₂" => atResidue (C) (A₀)
local notation "Δ" => geometricLayers (c₀) (A₁) (A₂)
local notation "π₀" => digits_surjective (C) (TateData.prime D₀) (N₀) (TateData.size D₀)
local notation "H₀" => switched E p a hp good K χ lc ψ e m

open AllPlaces Duality
open ECPoints.RelativeTwist.Transport
variable (odd : 2 < p.val)
local notation "ξ₀" => pulled p a χ ψ e
local notation "H₁" => MonoidHom.comp (H₀) (π s)
local notation "H₂" => RelativeTwist.rep (kernel (pow_succ p.val a)) E p (ξ₀)
local notation "j₀" => absoluteClasses E p a hp good K χ lc ψ e m
local notation "X₁" => siteBaseline E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet
local notation "T₁" => NorthBridge.retained M
local notation "U₁" => Baseline.places (X₁) (character K.C.root e)
local notation "S₀" => Retained.subgroup (T₁) (H₀) (discarded s) (U₁)
local notation "S₁" => RelativeTwist.sel (kernel (pow_succ p.val a)) E p (ξ₀)
local notation "L₁" => RelativeTwist.selModule E p a (ξ₀) K

include odd in
theorem selmer_iff (x : H1 (H₁) (𝓝)) : x ∈ (S₀) ↔ (j₀) x ∈ (S₁) := by
  obtain ⟨z,rfl⟩ := (boundaries (H₁) (𝓝)).mkQ_surjective x
  refine ((T₁).mem_subgroup (H₀) (discarded s) (U₁) _).trans ?_
  refine Iff.trans ?_ (geometric_tests E p a hp good K χ lc ψ e m z).symm
  have hr (v : s) :=
    (Signed.retained_at M (H₀) v ((U₁) v) z).trans
      (retained_mem E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet e v odd
        (Signed.atPrimeCycle v.val (H₀) z))
  have ho (q : Nat.Primes) (hq : q ∉ s) :=
    omitted_mem E p a hp good K χ lc ψ e m q lcψ hq z
  constructor
  · rintro ⟨r,t⟩ q
    by_cases h : q ∈ s
    · exact (hr ⟨q,h⟩).mp (r ⟨q,h⟩)
    · exact (ho q h).mp (t ⟨q,h⟩)
  · exact fun h => ⟨fun v => (hr v).mpr (h v.val),
      fun q => (ho q.val q.property).mpr (h q.val)⟩

def selAdd : (S₀) ≃+ (S₁) :=
  subgroup (j₀) (S₀).toAddSubgroup (S₁)
    (selmer_iff E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet e odd)

local notation "g₁" => selAdd E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet e odd

theorem sel_root (x : S₀) :
    letI := L₁
    (g₁) ((C).u • x) = (C).u • (g₁) x := by
  let := L₁
  rw [RelativeTwist.scalar_root]
  apply Subtype.ext
  exact class_root E p a hp good K χ lc ψ e m x.val

theorem sel_primary (x : S₀) : ∃ n : ℕ, (C).π ^ n • x = 0 := by
  obtain ⟨n,hn⟩ := h1_primary E p a hp good K χ lc ψ e m x.val
  exact ⟨n,Subtype.ext hn⟩

def selmerEquiv :
    letI := L₁
    (S₀) ≃ₗ[K.A] (S₁) :=
  letI := L₁
  { toAddEquiv := g₁
    map_smul' := PrimaryOrder.linear_of_root (C) ((C).digits (π₀))
      (sel_primary E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet e)
      (g₁).toAddMonoidHom
      (sel_root E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet e odd) }

def dualEquiv (U : Type*) [AddCommGroup U] (r : K.A) :
    letI := L₁
    ModScalar (StarDual (S₀) U) r ≃ₗ[K.A] ModScalar (StarDual (S₁) U) r :=
  letI := L₁
  AllPlaces.charactersMod
    (selmerEquiv E p a hp good K χ lc M quiet ψ lcψ fixed hm hquiet e odd) U r

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.selmer_iff
#print axioms ECPoints.Global.NorthBridge.Higher.selmerEquiv
#print axioms ECPoints.Global.NorthBridge.Higher.dualEquiv
