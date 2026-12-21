import Bridge.SignedLang

/-!
# The omitted-prime test in the simultaneous presentation

At a good prime outside the support the total character is unramified.
An actual geometric primitive gives inertia vanishing coordinatewise.
Conversely an unramified primary cocycle has a primary primitive by
the Frobenius argument. No scalar trace or chart choice is needed here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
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


omit [DecidableEq ι] in
theorem principal_inertia (hq : q ∉ s) (z : cycles (μ) (𝓝))
    (hz : Principal (U) (fun g => (ι₀) (z.val g).val)) :
    ∀ i ∈ North.inertia q, z.val i = 0 := by
  obtain ⟨y,hy⟩ := hz
  intro i hi
  have h0 : (ξ) (.ofMul i) = 0 := by
    change total χ ψ e (.ofMul ((j) i)) = 0
    rw [omitted_loc q hq i hi]
    exact map_zero _
  have hne : q ≠ p := fun h => hq (h.symm ▸ hp)
  let w := (ι₀) (z.val i).val
  obtain ⟨n,hn⟩ := local_primary E p hp good C complete χ lc q (z.val i)
  have he : (U) i y - y = w := congrFun hy i
  apply (i₀).injective
  rw [map_zero]
  change w = 0
  apply Subtype.ext
  funext t
  have hm : Curve.localAction E q i (y.val t) - y.val t = w.val t := by
    have h := congrArg (fun a => a.val t) he
    change ((U) i y).val t - y.val t = w.val t at h
    rwa [Twist.localU,Twist.action_apply,h0,sub_zero] at h
  have fix : Curve.localAction E q i (p.val ^ n • y.val t) = p.val ^ n • y.val t := by
    rw [map_nsmul,← sub_eq_zero,← smul_sub,hm]
    exact congrArg (fun a => a.val t) hn
  rw [← hm,Curve.local_inertial_division E q (good q hq) _
    (Curve.residue_characteristic p hne n) i hi _ fix,sub_self]
  rfl

include lcψ in
omit [DecidableEq ι] in
theorem omitted_principal (hq : q ∉ s) (z : cycles (μ) (𝓝)) :
    (∀ i ∈ North.inertia q, z.val i = 0) ↔
      Principal (U) (fun g => (ι₀) (z.val g).val) := by
  refine ⟨?_,principal_inertia E p hp good C complete χ lc ψ e m q hq z⟩
  intro hz
  obtain ⟨x,hx⟩ := (class_zero z).mp
    ((omitted_zero E p hp good C complete χ lc ψ lcψ e m q hq z).mp hz)
  refine ⟨(i₀).i x,?_⟩
  change delta (U) ((i₀).i x) = (i₀).i ∘ z.val
  rw [← hx]
  funext g
  exact (congrArg (· - (i₀).i x) ((i₀).act g x).symm).trans
    (map_sub (i₀).i ((μ) g x) x).symm


section Discarded

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (H : GKS (supQ s) →* Module.End R V)

def atPrimeCycle :
    cycles (H.comp (π s)) (𝓝) →ₗ[R] cycles (H.comp (j)) (𝓝) :=
  AllPlaces.pullZ _ _ (North.loc q) (fun _ => (North.continuous_loc q).continuousAt)
    (fun g => congrArg H (loc_square s q g).symm)

theorem discarded_test (hq : q ∉ s) (z : cycles (H.comp (π s)) (𝓝)) :
    AllPlaces.onSubgroup (H.comp (π s)) (𝓝) (discarded s ⟨q,hq⟩)
      ((boundaries (H.comp (π s)) (𝓝)).mkQ z) = 0 ↔
      ∀ i ∈ North.inertia q, (atPrimeCycle q H z).val i = 0 := by
  have inert : ∀ a ∈ discarded s ⟨q,hq⟩, ∀ x, (H.comp (π s)) a x = x := by
    intro a ha x
    change H (π s a) x = x
    rw [(π s).mem_ker.mp (discarded_le s _ ha),map_one]
    rfl
  refine (GoodPlace.unramified_iff inert z).trans ?_
  change (∀ a ∈ discarded s ⟨q,hq⟩, z.val a = 0) ↔
    ∀ i ∈ North.inertia q, z.val (North.loc q i) = 0
  constructor
  · exact fun h i hi => h (North.loc q i) ⟨i,hi,rfl⟩
  · rintro h _ ⟨i,hi,rfl⟩
    exact h i hi

end Discarded

include lcψ in
omit [DecidableEq ι] in
theorem omitted_mem (hq : q ∉ s) (z : cycles ((H₀).comp (π s)) (𝓝)) :
    AllPlaces.onSubgroup ((H₀).comp (π s)) (𝓝) (discarded s ⟨q,hq⟩)
      ((boundaries ((H₀).comp (π s)) (𝓝)).mkQ z) = 0 ↔
      Principal (U) (fun g => (ι₀) (z.val (North.loc q g)).val) :=
  (discarded_test q (H₀) hq z).trans
    (omitted_principal E p hp good C complete χ lc ψ lcψ e m q hq (atPrimeCycle q (H₀) z))

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.principal_inertia
#print axioms ECPoints.Global.NorthBridge.Signed.omitted_principal
#print axioms ECPoints.Global.NorthBridge.Signed.discarded_test
#print axioms ECPoints.Global.NorthBridge.Signed.omitted_mem
