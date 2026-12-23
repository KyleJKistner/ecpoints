import MRField.Release.Bridge.ProcyclicUnitCycles
import MRField.Release.Bridge.GKSSupport

/-!
# The exact sequence for removing auxiliary places

For J = T minus S, the valuation of the Kummer representative at v
is detected by one inertia element at v. The kernel of restriction
to these coordinates consists of the characters inflated from S.
The image is exactly the T-unit relation space in the presentation of
the S-class group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5100
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Arith.Idele
open Module
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  {S U : Set (FinPlace K)} {t : Set Nat.Primes}

local notation "k" => ZMod p

section Inflation
variable (hSU : S ⊆ U)

/-- Inflate a first cohomology class along the actual projection. -/
def grow (p : ℕ) [Fact p.Prime] (hSU : S ⊆ U) :
    Characters p S →ₗ[ZMod p] Characters p U where
  toFun f := ⟨f.val ∘ Arithmetic.projection hSU,
    f.property.1.comp_continuous (Arithmetic.projection_quotient hSU).continuous,
    fun g h => by
      simp only [Function.comp_apply,map_mul]
      exact f.property.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem grow_injective (p : ℕ) [Fact p.Prime] : Function.Injective (grow p hSU) := by
  intro f g e
  apply Subtype.ext
  funext x
  obtain ⟨y,rfl⟩ := (Arithmetic.projection_quotient hSU).surjective x
  exact congrFun (congrArg Subtype.val e) y

local notation "π" => QuotientGroup.mk' (ramKernel U)

theorem in_grow (z : Characters p U)
    (off : ∀ v ∉ S, ∀ i ∈ inertiaGroup v, z.val (π i) = 0) :
    z ∈ (grow p hSU).range := by
  let a : GK K →* Multiplicative k := MonoidHom.mk'
    (fun g => Multiplicative.ofAdd (z.val (π g))) (fun g h => by
      rw [map_mul]
      exact congrArg Multiplicative.ofAdd
        ((show z.val (π g * π h) = z.val (π h) + z.val (π g)
          from z.property.2 _ _).trans (add_comm _ _)))
  have lc : IsLocallyConstant a :=
    (z.property.1.comp_continuous QuotientGroup.continuous_mk).comp Multiplicative.ofAdd
  have sub : ramKernel S ≤ a.ker := ramKernel_le_normal S
    (lc.isClosed_fiber 1) (fun v hv i hi => congrArg Multiplicative.ofAdd (off v hv i hi))
  let b := QuotientGroup.lift (ramKernel S) a sub
  have hb : IsLocallyConstant b := by
    intro W
    rw [← (QuotientGroup.isQuotientMap_mk (ramKernel S)).isOpen_preimage]
    exact lc W
  let w : Characters p S := ⟨fun g => (b g).toAdd,hb.comp Multiplicative.toAdd,fun g h => by
    change (b (g*h)).toAdd = (b h).toAdd + (b g).toAdd
    rw [map_mul,add_comm]
    rfl⟩
  refine ⟨w,Subtype.ext (funext fun g => ?_)⟩
  obtain ⟨i,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel U) g
  rfl

end Inflation

variable (p) in
def probe (v : FinPlace K) : GK K := (tame_nonzero p v).choose

theorem probe_mem (p : ℕ) [Fact p.Prime] (v : FinPlace K) :
    probe p v ∈ inertiaGroup v := (tame_nonzero p v).choose_spec.1

theorem probe_ne (p : ℕ) [Fact p.Prime] (v : FinPlace K) :
    tame p v (probe p v) ≠ 0 := (tame_nonzero p v).choose_spec.2

local notation "T" => Detection.support K t
local notation "J" => Extra S t
local notation "π" => QuotientGroup.mk' (ramKernel T)

variable (p S t) in
def read : Characters p T →ₗ[k] (J → k) where
  toFun z v := z.val (π (probe p v.val)) / tame p v.val (probe p v.val)
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _

variable (fix : ∀ g, tateLine K p g = 1)
  (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ t)
  (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
  (hc : Clears K t)
include away

theorem read_cycle (u : SUnits K t) (v : J) :
    read p S t (Detection.cycle fix hp u) v = (valuation v.val u.val : k) := by
  change (Detection.cycle fix hp u).val (π (probe p v.val)) / _ = _
  rw [Detection.cycle_apply,cocycle_tame (away v.val v.property.2) _ (probe_mem p _),
    mul_div_cancel_right₀ _ (probe_ne p _)]

include fix hp hc

theorem read_range : (read p S t).range = unitRelations p S t := by
  apply Submodule.ext
  intro d
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨u,rfl⟩ := character_unit fix hp hc z
    exact ⟨u,read_cycle fix hp away u⟩
  · rintro ⟨u,hu⟩
    exact ⟨Detection.cycle fix hp u,funext fun v =>
      (read_cycle fix hp away u v).trans (hu v).symm⟩

theorem read_ker (hST : S ⊆ T) : (read p S t).ker = (grow p hST).range := by
  apply Submodule.ext
  intro z
  rw [LinearMap.mem_ker]
  constructor
  · intro hz
    obtain ⟨u,rfl⟩ := character_unit fix hp hc z
    apply in_grow hST
    intro v hv i hi
    rw [Detection.cycle_apply,cocycle_tame (away v hv) _ hi]
    by_cases ht : v ∈ T
    · let j : J := ⟨v,ht,hv⟩
      have e : (valuation v u.val : k) = 0 :=
        (read_cycle fix hp away u j).symm.trans (congrFun hz j)
      rw [e,zero_mul]
    · rw [unit_off u v ht,Int.cast_zero,zero_mul]
  · rintro ⟨f,rfl⟩
    funext v
    have e : QuotientGroup.mk' (ramKernel S) (probe p v.val) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (inertiaGroup_le_ramKernel S v.property.2 (probe_mem p v.val))
    change f.val (QuotientGroup.mk' (ramKernel S) (probe p v.val)) / _ = 0
    rw [e,value_one,zero_div]

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.read_range
#print axioms ECPoints.Global.Procyclic.Defect.read_ker
