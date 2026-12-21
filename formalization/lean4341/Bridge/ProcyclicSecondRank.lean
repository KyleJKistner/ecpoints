import Bridge.ProcyclicClassRank

/-!
# Degree two at the original support

Finiteness follows already from the kernel calculation. Conditional
only on descent of supported absolute classes, the known absolute
sum relation computes the image dimension. The resulting rank is
|S| - 1 plus the S-class correction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.Local Modularity.Def.LocalEP
open Cyclic Module

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) (odd : 2 < p)

local notation "k" => ZMod p
local notation "C" => quotientConditions S away

include away in
theorem support_nonempty : Nonempty S := by
  let ι : qbar →+* Qpbar p := LocalCoh.Base.ι p
  have h : finPlace K ι ∈ S := by
    by_contra he
    have e := away _ he
    rw [resPrime_finPlace] at e
    exact e (dvd_refl _)
  exact ⟨_,h⟩

def readings : (C).H2 →ₗ[k] (S → k) :=
  LinearMap.pi fun v : S => (evaluate (pointAt v.val) odd).comp (inflate S away)

theorem readings_ker : (readings S away odd).ker = (inflate S away).ker := by
  apply Submodule.ext
  intro x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact ⟨fun e => supported_zero odd _ (inflate_supported S away x) (congrFun e),
    fun e => funext fun v => by
      change evaluate (pointAt v.val) odd (inflate S away x) = 0
      rw [e,map_zero]⟩

include odd in
theorem second_finite (hs : S.Finite) : Finite (C).H2 := by
  have := hs.to_subtype
  have := inflation_finite S away hs
  apply finite_mid (f := (inflate S away).ker.subtype) (g := readings S away odd)
  intro x
  rw [← LinearMap.mem_ker,readings_ker]
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩

variable [Fintype S]

variable (p) in
def total : (S → k) →ₗ[k] k where
  toFun b := ∑ v, b v
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c b := by simp only [Pi.smul_apply,Finset.smul_sum,RingHom.id_apply]

include away in
theorem total_rank : finrank k (total p S).ker + 1 = Nat.card S := by
  classical
  obtain ⟨a⟩ := support_nonempty S away
  have sur : Function.Surjective (total p S) := by
    intro r
    exact ⟨fun v => if v = a then r else 0,by simp [total]⟩
  have e := (total p S).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self,finrank_pi,
    ← Nat.card_eq_fintype_card,add_comm] at e
  exact e

variable (descent : ∀ u : (absoluteConditions K p).H2, Supported S u →
  ∃ w, inflate S away w = u)
include descent

theorem readings_range : (readings S away odd).range = (total p S).ker := by
  apply Submodule.ext
  intro b
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    exact absolute_sum S odd _ (inflate_supported S away x)
  intro hb
  obtain ⟨x,hx⟩ := (descent_iff S away odd).mp descent b hb
  refine ⟨x,funext fun v => ?_⟩
  exact (coordinate_inflation S away odd x v).symm.trans (hx v)

include odd in
theorem second_rank_add_one :
    finrank k (C).H2 + 1 = Nat.card S + classRank p S := by
  have := second_finite S away odd (Set.toFinite S)
  have e := (readings S away odd).finrank_range_add_finrank_ker
  rw [readings_range S away odd descent,readings_ker,inflation_rank] at e
  have d := total_rank S away
  omega

include odd in
theorem second_rank :
    finrank k (C).H2 = Nat.card S - 1 + classRank p S := by
  have e := second_rank_add_one S away odd descent
  have d := total_rank S away
  omega

include odd in
theorem second_card :
    Nat.card (C).H2 = p^(Nat.card S - 1 + classRank p S) := by
  have := second_finite S away odd (Set.toFinite S)
  rw [Module.natCard_eq_pow_finrank (K := k),Nat.card_zmod,second_rank S away odd descent]

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.second_finite
#print axioms ECPoints.Global.Procyclic.Defect.second_rank
#print axioms ECPoints.Global.Procyclic.Defect.second_card
