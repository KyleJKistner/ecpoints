import Bridge.PowerColumns
import Bridge.PowerResult

/-!
# The full relative p-primary group

The union of the geometric division kernels in the archived tower
is canonically equivalent to the actual p-primary relative tuples
over the algebraic closure. This uses all p-primary points being
unramified outside the chosen support.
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

abbrev inclusion (s : Set Nat.Primes) :
    Core p.val (p.val^a) (nS) (unramifiedPoints E s) →+
      Tuples (B) (Tate.Geom E) :=
  (toTuple (B) (unramifiedPoints E s).subtype).comp
    (primitiveEquiv (pow_succ p.val a) (unramifiedPoints E s)).toAddMonoidHom

omit [E.IsElliptic] in
lemma inclusion_inj (s : Set Nat.Primes) : Injective (inclusion E p a s) :=
  (RelativeTwist.toTuple_injective (B) Subtype.val_injective).comp
    (primitiveEquiv (pow_succ p.val a) (unramifiedPoints E s)).injective

include hp good in
theorem primary_lift (x : T₀) : ∃ y, inclusion E p a s y = x.val := by
  obtain ⟨n,hn⟩ := x.property
  let w : Fin (nS) → (P) := fun i =>
    ⟨x.val.val i,torsion_mem E p hp good n (congrFun (congrArg Subtype.val hn) i)⟩
  have hw (i : Fin (nS)) : ∑ b : B, w (i+b.val) = 0 := by
    apply (P).subtype_injective
    rw [map_sum,map_zero]
    exact x.val.property i
  exact ⟨(primitiveEquiv (pow_succ p.val a) (P)).symm ⟨w,hw⟩,rfl⟩

abbrev signedTower :
    Tower (C).π (integral (A₀)) (𝓝) (twist E p a hp good K χ) :=
  letI := M₀
  (D).frameAt (u) (A₀) (ρ₀)

local notation "W₀" => signedTower E p a hp good K χ lc
theorem signedCompatible : (W₀).Compatible :=
  letI := M₀
  (D).frameAt_compatible (u) (A₀) (ρ₀)

local notation "c₀" => signedCompatible E p a hp good K χ lc

abbrev signedGroup : AddSubgroup (T) := primaryGroup (c₀)

local notation "V₀" => signedGroup E p a hp good K χ lc

lemma signed_phi (n : ℕ) (x : T) :
    letI := M₀
    ((W₀).φ ^ n) x = (C).uniformInOrder ^ n • x := by
  let := M₀
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ' (W₀).φ,pow_succ' (C).uniformInOrder,mul_smul]
    exact congrArg ((W₀).φ) ih

lemma signed_mem (x : T) :
    x ∈ (V₀) ↔ inclusion E p a s x ∈ (T₀) := by
  let := M₀
  have dir (n : ℕ) (hx : ((W₀).φ ^ n) x = 0) : p.val ^ n • x = 0 := by
    have hz : (C).uniformInOrder ^ n • x = 0 :=
      (signed_phi E p a hp good K χ lc n x).symm.trans hx
    rw [← Nat.cast_smul_eq_nsmul (C).order,Nat.cast_pow,← factor_mul (C) (D₀) (N₀) K.primitive,
      mul_pow,mul_comm,mul_smul,hz,smul_zero]
  constructor
  · rintro ⟨n,v,rfl⟩
    exact ⟨n,(map_nsmul _ _ _).symm.trans
      ((congrArg (inclusion E p a s) (dir n ((W₀).killed n v))).trans (map_zero _))⟩
  · rintro ⟨n,hn⟩
    have hx : p.val ^ n • x = 0 := inclusion_inj E p a s (by
      rw [map_nsmul,map_zero]
      exact hn)
    obtain ⟨z,hz⟩ := pow_dvd_pow_of_dvd (RelativeTwist.Completion.order_divides (C) (I) (N₀)) n
    have hk : ((W₀).φ ^ ((nS)*n)) x = 0 := by
      refine (signed_phi E p a hp good K χ lc _ _).trans ?_
      rw [pow_mul,hz,mul_comm,mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,hx,smul_zero]
    exact ⟨_,(W₀).onto_torsion _ x hk⟩

def primaryEquiv : (V₀) ≃+ (T₀) :=
  let f₀ := ((inclusion E p a s).comp (V₀).subtype).codRestrict (T₀)
    (fun x => (signed_mem E p a hp good K χ lc x.val).mp x.property)
  AddEquiv.ofBijective f₀ (by
    constructor
    · exact fun _ _ h => Subtype.ext (inclusion_inj E p a s (congrArg Subtype.val h))
    · intro z
      obtain ⟨x,h⟩ := primary_lift E p a hp good z
      have hx : x ∈ (V₀) := (signed_mem E p a hp good K χ lc x).mpr (h.symm ▸ z.property)
      exact ⟨⟨x,hx⟩,Subtype.ext h⟩)

local notation "b₀" => primaryEquiv E p a hp good K χ lc

theorem primary_val (x : V₀) : ((b₀) x).val = inclusion E p a s x.val := rfl

theorem primary_apply (x : V₀) (i : Fin (nS)) : ((b₀) x).val.val i = (x.val.val i).val := rfl

theorem primary_rotate (x : V₀) :
    ((b₀) ((C).u • x)).val = translate (B) 1 ((b₀) x).val := by
  let := M₀
  have h : ((C).π • x).val = (C).uniformInOrder • x.val := Tower.scalar_phi (c₀) x
  change ((((C).u - 1) • x).val) = ((C).rootInOrder - 1) • x.val at h
  erw [sub_smul,one_smul,sub_smul,one_smul,
    tupleOrder_spec,AddSubgroup.coe_sub] at h
  rw [primary_val,primary_val,sub_left_inj.mp h]
  rfl

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.primaryEquiv
#print axioms ECPoints.Global.NorthBridge.Higher.primary_rotate
