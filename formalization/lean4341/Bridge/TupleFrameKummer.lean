import Bridge.TupleWeilFrame
import Selmer.FramePair

/-!
# Finite cyclotomic Kummer conditions on the actual twist

All objects here are on the finite frame over O/π^m with the archived
form, cochains, cocycles, quotient and geometric Kummer condition.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast ECPoints.Tate

open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ArithDual ArithDual.Audit
open scoped Fin.CommRing

open Module
namespace Twist.Higher
open TupleLevel
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (m : ℕ)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "A" => localGeom E q
local notation "M" => Tuples p.val A
local notation "L" => level p.val A m
local notation "W" => source p.val A m
local notation "N" => period p.val m
local notation "jQ" => Rat.castHom (QL q)
local notation "eN" => symbol E N jQ
local notation "I" => Fin p.val
local notation "U" => localU E p q χ
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "J" => rho E p q m χ
local notation "b" => unscaled E p q m
variable {O : Type} [CommRing O] [StarRing O]
  (C : Cyclo.Data O (ZMod p.val) p.val)
local notation "S" => Cyclo.Data.R C m
local notation "σ" => Coeff.action C m A
local notation "Dμ" => S →+ Additive Kˣ

local notation "P" => characterPair E p q m C
local notation "T" => tor A (p.val^m)
local notation "V" => Two → S
local notation "Φ" => Selmer.SwitchRing.Frame.form S
local notation "τ" => Coeff.translate

local notation "ψ" => twistMultiplier p q m C

namespace WeilFrame
variable {E p q m C} (F : WeilFrame E p q m C)
local notation "r" => F.rep χ
local notation "Z" => FibreSubgroup.cycles r (𝓝)

def embed : KummerPreimage.Embedding r U where
  i := (level p.val A m).subtype.comp F.i.toAddMonoidHom
  injective := Subtype.val_injective.comp F.i.injective
  act g x := congrArg Subtype.val (F.rep_apply χ g x)

def image := Wild.kummer (F.embed χ) (𝓝)

lemma mk_mem (z : Z) :
    (boundaries r (𝓝)).mkQ z ∈ F.image χ ↔ Kummer E p q m χ (F.i ∘ z.val) := by
  rw [image,Wild.mem_kummer]
  exact ⟨fun ⟨x,hx⟩ => ⟨x,fun g => congrFun hx g⟩,fun ⟨x,hx⟩ => ⟨x,funext hx⟩⟩

lemma is_cycle (z : G → (V)) :
    z ∈ FibreSubgroup.cycles r (𝓝) ↔ Regular E p q m χ (F.i ∘ z) := by
  constructor
  · intro h
    refine ⟨((IsLocallyConstant.iff_eventually_eq z).mpr h.1).comp F.i,fun g k => ?_⟩
    have ht : r g (z k) - z (g*k) + z g = 0 := congrFun (congrFun h.2 g) k
    rw [sub_add_eq_add_sub,sub_eq_zero,add_comm] at ht
    simp only [Function.comp_apply,← ht,map_add,F.rep_apply]
  · rintro ⟨a,t⟩
    refine ⟨?_,?_⟩
    · intro g
      filter_upwards [a.eventually_eq g] with h hh
      exact F.i.injective hh
    change d1 r z = 0
    funext g k
    change r g (z k) - z (g*k) + z g = 0
    apply F.i.injective
    rw [map_add,map_sub,F.rep_apply,map_zero]
    change J g (F.i (z k)) - (F.i ∘ z) (g*k) + F.i (z g) = 0
    rw [t]
    simp only [Function.comp_apply]
    abel

variable (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

def divisionAt : Wild.Division (0 : S) (𝓝) (F.embed χ) where
  φ := phi E p q ^ m
  onto := (Higher.divisionAt E p q m χ lc).onto
  commute := (Higher.divisionAt E p q m χ lc).commute
  orbit := orbit E p q χ lc
  scalar x := by
    rw [zero_smul,map_zero]
    exact (F.i x).property
  kernel x hx := ⟨F.i.symm ⟨x,hx⟩,congrArg Subtype.val (F.i.apply_symm_apply _)⟩
  primary x := ⟨1,by rw [pow_one,zero_smul]⟩

lemma rational_map :
    (F.divisionAt χ lc).rationalMap = rationalPhi E p q χ lc ^ m :=
  AddMonoidHom.ext fun x => Subtype.ext (power E p q χ lc m x).symm

def point_equiv :
    Index.cokernel (rationalPhi E p q χ lc ^ m) ≃+ F.image χ := by
  rw [← F.rational_map χ lc]
  exact Uniform.imageEquiv (F.divisionAt χ lc)

include lc in
theorem image_size :
    Finite (F.image χ) ∧ Nat.card (F.image χ) =
      p.val ^ ((if q = p then 1 else 0)*m) * Nat.card (Representation.invariants r) := by
  let f := F.divisionAt χ lc
  have h := (phi_index E p q χ lc m).2
  rw [← F.rational_map χ lc] at h
  have hf : Finite (Index.cokernel f.rationalMap) := h.1
  refine ⟨Finite.of_equiv _ (Uniform.imageEquiv f).toEquiv,?_⟩
  exact (Nat.card_congr (Uniform.imageEquiv f).toEquiv).symm.trans (h.2.trans
    (congrArg (_ * ·) (Nat.card_congr (Uniform.fixed f).toEquiv).symm))

include lc in
theorem orthogonal (z w : Z) (hz : (boundaries r (𝓝)).mkQ z ∈ F.image χ)
    (hw : (boundaries r (𝓝)).mkQ w ∈ F.image χ) :
    ∃ a : G → S, LC₁ (𝓝) a ∧ s1 ψ a = cup11 Φ r z.val w.val := by
  obtain ⟨a,ha,he⟩ := (F.cup_transfer χ z.val w.val).mp
    (coherent_primitive E p q m χ C lc ((F.mk_mem χ z).mp hz) ((F.mk_mem χ w).mp hw))
  exact ⟨a,(IsLocallyConstant.iff_eventually_eq _).mp ha,he⟩

include lc in
theorem self_dual (hp : 3 ≤ p.val) (hm : m ≠ 0) (z : Z) :
    (boundaries r (𝓝)).mkQ z ∈ F.image χ ↔
      ∀ w : Z, (boundaries r (𝓝)).mkQ w ∈ F.image χ →
        ∃ a : G → S, LC₁ (𝓝) a ∧ s1 ψ a = cup11 Φ r z.val w.val := by
  refine ⟨fun hz w => F.orthogonal χ lc z w hz,?_⟩
  intro ht
  apply (F.mk_mem χ z).mpr
  apply (full_annihilator E p q m χ C lc hp hm _ ((F.is_cycle χ z.val).mp z.property)).mpr
  intro w hw
  let v := F.i.symm ∘ w
  have hv : F.i ∘ v = w := funext fun g => F.i.apply_symm_apply _
  let t : Z := ⟨v,(F.is_cycle χ v).mpr (hv.symm ▸ regular E p q m χ lc hw)⟩
  obtain ⟨a,ha,he⟩ := ht t ((F.mk_mem χ t).mpr (show Kummer E p q m χ (F.i ∘ v) by rwa [hv]))
  have h := (F.cup_transfer χ z.val v).mpr
    ⟨a,(IsLocallyConstant.iff_eventually_eq _).mpr ha,he⟩
  rw [← hv]
  exact h

end WeilFrame
end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.WeilFrame.image_size
#print axioms ECPoints.PadicChart.Twist.Higher.WeilFrame.orthogonal
#print axioms ECPoints.PadicChart.Twist.Higher.WeilFrame.self_dual
