import MRField.Release.Bridge.ProcyclicUnitExact
import MRField.Release.MRScout.Valuations

/-!
# Scalar readings on an arbitrary set of moving places
K is the fixed splitting field containing μ_p. The support S is fixed
and clears the class group. U is any finite set of places containing S.
No restriction to whole fibres of rational primes in U is necessary.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace MRScout.Equivariant
open Module LinearMap Function

variable {k X W Y H Γ : Type} [Field k] [Fintype Γ]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  [AddCommGroup H] [Module k H] [FiniteDimensional k H]

/-- The dimension loss is bounded by the original scalar kernel even
when the order of Γ is divisible by the characteristic. -/
theorem family (T : X →ₗ[k] W) (ht : Surjective T)
    (act : Γ → Module.End k (H →ₗ[k] X))
    (target : Y →ₗ[k] H →ₗ[k] W)
    (stable : ∀ g z y, T.comp z = target y → T.comp (act g z) = target y) :
    ∃ (A : Submodule k Y) (lift : Y →ₗ[k] H →ₗ[k] X),
      (∀ y, T.comp (lift y) = target y) ∧
      (∀ y ∈ A, ∀ g, act g (lift y) = lift y) ∧
      finrank k Y ≤ finrank k A + Fintype.card Γ * (finrank k H * finrank k (ker T)) := by
  let R : (H →ₗ[k] X) →ₗ[k] (H →ₗ[k] W) := T.compRight k
  obtain ⟨j,hj⟩ := T.exists_rightInverse_of_surjective (range_eq_top.mpr ht)
  have undo (f : H →ₗ[k] W) : R (j.comp f) = f := by
    change (T.comp j).comp f = f
    rw [hj,LinearMap.id_comp]
  have hsR : Surjective R := fun f => ⟨_,undo f⟩
  have dim : finrank k (ker R) = finrank k H * finrank k (ker T) := by
    have a := R.finrank_range_add_finrank_ker
    have b := T.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hsR,finrank_top,Module.finrank_linearMap,Module.finrank_linearMap] at a
    rw [range_eq_top.mpr ht,finrank_top] at b
    rw [← b,Nat.left_distrib] at a
    exact Nat.add_left_cancel a
  let lift : Y →ₗ[k] H →ₗ[k] X := (j.compRight k).comp target
  have eq (y : Y) : R (lift y) = target y := undo _
  have agree (g : Γ) (y : Y) : R (act g (lift y)) = R (lift y) :=
    (stable _ _ _ (eq y)).trans (eq y).symm
  refine ⟨ker (Valuations.errors R lift act agree), lift, eq, fun y hy =>
    (Valuations.good R lift act agree y).mp hy,?_⟩
  have a := Valuations.cost R lift act agree
  rw [dim] at a
  exact a

end MRScout.Equivariant
#print axioms MRScout.Equivariant.family

namespace MRScout.Inertia
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}

local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable (p S U) in
def record :
    Characters p U →ₗ[k] ((U \ S : Set (FinPlace K)) → k) where
  toFun z v := z.val (π (probe p v.val)) / tame p v.val (probe p v.val)
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _

variable (fix : ∀ g, tateLine K p g = 1)
  (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s) (hc : Clears K s)
  (hs : s.Finite) (hu : U.Finite) (inc : Detection.support K s ⊆ U)

include fix in
theorem finite_chars (hu : U.Finite) : Finite (Characters p U) := by
  obtain ⟨t,ht,hp,hst,hc⟩ := clearing p hu
  have := large_finite fix hp hc ht
  exact Finite.of_injective _ (grow_injective hst p)

include fix hp in
theorem inertia (z : Characters p U) (v : (U \ V : Set (FinPlace K))) (i : GK K)
    (hi : i ∈ inertiaGroup v.val) :
    z.val (π i) = record p V U z v * tame p v.val i := by
  obtain ⟨a,ha⟩ := character_kummer fix z
  have hn := Detection.away hp v.val v.property.2
  change z.val (π i) = z.val (π (probe p v.val)) / _ * _
  rw [ha,ha,cocycle_tame hn a hi,cocycle_tame hn a (probe_mem p _),
    mul_div_cancel_right₀ _ (probe_ne p _)]

include fix hp inc in
theorem kernel : (record p V U).ker = (grow p inc).range := by
  apply Submodule.ext
  intro z
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    refine ECPoints.Global.Procyclic.Defect.in_grow inc z ?_
    intro v hv i hi
    by_cases h : v ∈ U
    · rw [inertia fix hp z ⟨v,h,hv⟩ i hi,hz,Pi.zero_apply,zero_mul]
    · have e : π i = 1 := (QuotientGroup.eq_one_iff _).mpr
        (inertiaGroup_le_ramKernel U h hi)
      rw [e,value_one]
  · rintro ⟨f,rfl⟩
    funext v
    have e : QuotientGroup.mk' (ramKernel V) (probe p v.val) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (inertiaGroup_le_ramKernel V v.property.2 (probe_mem p v.val))
    change f.val (QuotientGroup.mk' (ramKernel V) (probe p v.val)) / _ = 0
    rw [e,value_one,zero_div]

include fix hp hc hu inc in
theorem onto : Surjective (record p V U) := by
  intro f
  let J := U \ V
  let D := fun v : FinPlace K => if hv : v ∈ J then ((f ⟨v,hv⟩).val : ℤ) else (0 : ℤ)
  have fin : {v | D v ≠ 0}.Finite := hu.subset <| by
    intro v hv
    by_contra h
    have hj : v ∉ J := fun s => h s.1
    exact hv (dite_eq_right hj)
  obtain ⟨a,ha⟩ := realize_off hc D fin
  have no : ramKernel U ≤ (Kummer.character fix a).ker := by
    have closed := ((IsLocallyConstant.iff_eventually_eq _).mpr (Kummer.lc p a)).isClosed_fiber 0
    apply ramKernel_le_normal U closed
    intro v hv i hi
    have hn : v ∉ V := fun h => hv (inc h)
    have hj : v ∉ J := fun h => hv h.1
    change Kummer.cocycle p a i = 0
    rw [cocycle_tame (Detection.away hp v hn) a hi,ha v hn,
      show D v = 0 from dite_eq_right hj,Int.cast_zero,zero_mul]
  let b := QuotientGroup.lift (ramKernel U) (Kummer.character fix a) no
  have lc : IsLocallyConstant b := by
    intro W
    rw [← (QuotientGroup.isQuotientMap_mk (ramKernel U)).isOpen_preimage]
    exact (((IsLocallyConstant.iff_eventually_eq _).mpr (Kummer.lc p a)).comp ofAdd) W
  let z : Characters p U := ⟨fun g => (b g).toAdd,lc.comp toAdd,fun g h => by
    change (b (g*h)).toAdd = (b h).toAdd + (b g).toAdd
    rw [map_mul,add_comm]
    rfl⟩
  refine ⟨z,funext fun v => ?_⟩
  change Kummer.cocycle p a (probe p v.val) / tame p v.val (probe p v.val) = f v
  rw [cocycle_tame (Detection.away hp _ v.property.2) a (probe_mem p _),
    mul_div_cancel_right₀ _ (probe_ne p _),ha v.val v.property.2]
  unfold D
  rw [dite_eq_left (show v.val ∈ J from v.property),Int.cast_natCast, ZMod.natCast_zmod_val]

include fix hp inc hs in
theorem fixed_cost :
    finrank k (record p V U).ker = finrank k (Characters p V) := by
  have := finite_chars fix (Detection.support_finite K hs)
  rw [kernel fix hp inc,LinearMap.finrank_range_of_inj (grow_injective inc p)]

include fix hp hc hu inc in
theorem section_exists : ∃ lift : ((U \ V : Set (FinPlace K)) → k) →ₗ[k] Characters p U,
    (record p V U).comp lift = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective (record p V U)
    (LinearMap.range_eq_top.mpr (onto fix hp hc hu inc))

open LinearMap

/- Select liftable parameters and pay only for the original support.
The invariance hypothesis checks the valuation action on the prescribed
family. It is not an assumption about equivariance of any lift. -/
include fix hp hc hu inc hs in
theorem equivariant_family {Γ H Y : Type} [Fintype Γ] [AddCommGroup H] [Module k H]
    [FiniteDimensional k H] [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
    (act : Γ → Module.End k (H →ₗ[k] Characters p U))
    (target : Y →ₗ[k] H →ₗ[k] ((U \ V : Set (FinPlace K)) → k))
    (stable : ∀ g z y, (record p V U).comp z = target y →
      (record p V U).comp (act g z) = target y) :
    ∃ (A : Submodule k Y) (lift : Y →ₗ[k] H →ₗ[k] Characters p U),
      (∀ y, (record p V U).comp (lift y) = target y) ∧
      (∀ y ∈ A, ∀ g, act g (lift y) = lift y) ∧
      finrank k Y ≤ finrank k A +
        Fintype.card Γ * (finrank k H * finrank k (Characters p V)) := by
  have := finite_chars fix hu
  have : Finite (U \ V : Set (FinPlace K)) := hu.sdiff
  have h := Equivariant.family (record p V U) (onto fix hp hc hu inc) act target stable
  rw [fixed_cost fix hp hs inc] at h
  exact h

end MRScout.Inertia
#print axioms MRScout.Inertia.finite_chars
#print axioms MRScout.Inertia.inertia
#print axioms MRScout.Inertia.kernel
#print axioms MRScout.Inertia.onto
#print axioms MRScout.Inertia.fixed_cost
#print axioms MRScout.Inertia.section_exists
#print axioms MRScout.Inertia.equivariant_family
