import Bridge.PowerOmitted
import Bridge.PowerResidual

/-!
# Residual conditions outside a rational support

At an omitted place, include the residual cocycle into the divisible
tower by the first kernel. The infinite inertia criterion then tests
principality in exactly the same geometric relative tuples.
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

open ResidualRows ECPoints.Curve
local notation "R₁" => Frame.action (A₀) K.C.ρ
local notation "Z" => TowerTests.first (c₀) (A₁) (A₂) (character K.C.root e)
    (character_low K.C.root rfl e)
local notation "J" => GlobalTorsion.Sequence.restrict (Z) (j)

theorem first_local (x : Two → ZMod p) :
    (ι₀) (torsionMap (c₀) (A₂) x).val = diagonal E p a q x := by
  let := M₀
  obtain ⟨y,rfl⟩ := (A₂).onto x
  rw [torsionMap_eq]
  exact chart_first E p a hp good K χ lc q y

include hp good K lc m lcψ in
theorem outside_mk (hq : q ∉ s) (z : placeCycles (localRep E p q) (𝓝)) :
    (placeBoundaries _ _).mkQ z ∈ localTest E p a (η₀) q ↔
      ∀ i ∈ North.inertia q, z.val i = 0 := by
  have hz : z.val ∈ cycles ((R₁).comp (j)) (𝓝) := by
    rw [local_rep]
    exact z.property
  let w := (J).mapZ (𝓝) ⟨z.val,hz⟩
  have eq : diagonal E p a q ∘ z.val = fun g => (ι₀) (w.val g).val :=
    funext fun g => (first_local E p a hp good K χ lc q (z.val g)).symm
  rw [localTest,space_mk,eq]
  refine (omitted_principal E p a hp good K χ lc ψ e m q lcψ hq w).symm.trans ?_
  exact forall_congr' fun i => forall_congr' fun _ =>
    map_eq_zero_iff (J).i (J).injective

include hp good K lc lcψ in
theorem outside_specialization (hq : q ∉ s) :
    localTest E p a (η₀) q = unramifiedAt E p q := by
  apply Submodule.ext
  intro x
  rw [mem_unramifiedAt]
  constructor
  · obtain ⟨z,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective x
    exact fun hz => ⟨z,(outside_mk E p a hp good K χ lc ψ e 1 q lcψ hq z).mp hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact (outside_mk E p a hp good K χ lc ψ e 1 q lcψ hq z).mpr hz

include hp good K lc in
theorem outside_test (hq : q ∉ s) : localTest E p a χ q = unramifiedAt E p q := by
  let ψ₀ : Unit → Additive (R) →+ Fin (nS) := 0
  have eq : total χ ψ₀ 0 = χ := by
    apply AddMonoidHom.ext
    intro g
    change total χ ψ₀ 0 (.ofMul g.toMul) = χ (.ofMul g.toMul)
    rw [Arithmetic.total_apply]
    simp [ψ₀]
  rw [← eq]
  exact outside_specialization E p a hp good K χ lc ψ₀ 0 q
    (fun _ _ => Eventually.of_forall fun _ => rfl) hq

end ECPoints.Global.NorthBridge.Higher
#print axioms ECPoints.Global.NorthBridge.Higher.outside_test
