import Bridge.TowerLang
import Bridge.SignedTowerTests
import Bridge.ProcyclicNorth

/-!
# Frobenius on the full signed primary group

The local lattice makes the kernel of Frobenius minus one finite at
every omitted place. The torsion sequence and the finite kernel lemma
then give surjectivity without any auxiliary choice of a good model.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 180000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.PadicChart
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize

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
local notation "d₀" => multiplier E p hp good C complete
local notation "X₀" => chart E p hp good C complete χ lc

open Tower FibreSubgroup
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin p.val)
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (e : ι → Fin p.val) (m : ℕ) (q : Nat.Primes)

local notation "c₀" => signedCompatible E p hp good C complete χ lc
local notation "Y₀" => signedGroup E p hp good C complete χ lc
local notation "H₀" => switched E p hp good C complete χ lc ψ e m
local notation "j" => Prime.loc NorthBridge.point s q
local notation "ξ" => localChar p (total χ ψ e) q
local notation "U" => Twist.localU E p q (ξ)
local notation "ι₀" => localMap E p q s
local notation "μ" => MonoidHom.comp (H₀) (j)
local notation "i₀" => towerEmbedding E p hp good C complete χ lc ψ m e q


include lc lcψ in
omit [DecidableEq ι] in
theorem total_cont : LC₁ (𝓝) (fun g => total χ ψ e (.ofMul g)) := by
  intro g
  have h : ∀ᶠ y in 𝓝 g, ∀ i, ψ i (.ofMul y) = ψ i (.ofMul g) :=
    eventually_all.mpr fun i => lcψ i g
  filter_upwards [lc g,h] with y hy he
  simp only [total_apply,hy,he]

theorem finite_kernel (n : ℕ) :
    {x : Y₀ | C.π ^ n • x = 0}.Finite := by
  let T := torsionSequence (c₀) (Frame.level (A₀) (C.fJ n) (C.onto n) (C.ker n))
  exact (Set.finite_range T.i).subset (fun x hx => (T.exactness x).mp hx)

theorem local_primary (x : Y₀) : ∃ n : ℕ, p.val ^ n • (ι₀) x.val = 0 := by
  obtain ⟨n,hn⟩ := (primaryEquiv E p hp good C complete χ lc x).property
  exact ⟨n,(map_nsmul (absoluteLocal E p q) _ _).symm.trans
    ((congrArg (absoluteLocal E p q) hn).trans (map_zero _))⟩

include lcψ in
omit [DecidableEq ι] in
theorem finite_invariants : {x : Y₀ | ∀ g, (μ) g x = x}.Finite := by
  let L := Twist.pointLattice E p q (ξ)
    (localChar_lc p (total χ ψ e) (total_cont p χ lc ψ lcψ e) q)
  apply Set.Finite.of_finite_image (f := (i₀).i) _ (i₀).injective.injOn
  apply (L.finite_primary.image (rational (U)).subtype).subset
  rintro _ ⟨x,hx,rfl⟩
  have fixed : (i₀).i x ∈ rational (U) :=
    fun g => ((i₀).act g x).symm.trans (congrArg (i₀).i (hx g))
  obtain ⟨n,hn⟩ := local_primary E p hp good C complete χ lc q x
  exact ⟨⟨_,fixed⟩,⟨n,Subtype.ext hn⟩,rfl⟩


theorem omitted_loc (hq : q ∉ s) (g : North.GLoc q) (hg : g ∈ North.inertia q) :
    (j) g = 1 := (loc_square s q g).symm.trans (π_inertia q hq g hg)

omit [DecidableEq ι] in
theorem omitted_action (hq : q ∉ s) (g : North.GLoc q) (hg : g ∈ North.inertia q)
    (x : Y₀) : (μ) g x = x := by
  change (H₀) ((j) g) x = x
  rw [omitted_loc q hq g hg,map_one]
  rfl

include lcψ in
omit [DecidableEq ι] in
theorem local_orbits : GlobalTorsion.Orbits (μ) (𝓝) := by
  let L := geometricLayers (c₀) (atLevel C (A₀) (ν ψ) m) (atResidue C (A₀))
  intro y g
  have cont := (Prime.continuous_loc NorthBridge.point s q).continuousAt (x := g)
  exact cont.eventually (L.continuous (character C.root e) (switch_lc ψ lcψ) y ((j) g))

include lcψ in
omit [DecidableEq ι] in
theorem omitted_zero (hq : q ∉ s) (z : cycles (μ) (𝓝)) :
    (∀ i ∈ North.inertia q, z.val i = 0) ↔ (boundaries _ _).mkQ z = 0 :=
  TowerTests.vanishes_iff (primary (c₀)) (primary_divide (c₀))
    (finite_kernel E p hp good C complete χ lc)
    (Curve.north_generates q) (omitted_action E p hp good C complete χ lc ψ e m q hq)
    (local_orbits E p hp good C complete χ lc ψ lcψ e m q)
    (finite_invariants E p hp good C complete χ lc ψ lcψ e m q) z

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.finite_invariants
#print axioms ECPoints.Global.NorthBridge.Signed.omitted_zero
