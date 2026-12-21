import Bridge.DetectionExact

/-!
# Size of the target of local evaluation on trivial characters

Over any number field fixing the p-th roots of unity, all the local
characters taken together have twice the dimension of the detected
unit space for odd p. This uses the local computation for the Tate line,
and the degree formula over the rational prime p.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
namespace ECPoints.Global.Detection
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function
open Multiplicative NumberField
open scoped Classical
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ}
  [Fact p.Prime] {s : Set Nat.Primes}
local notation "k" => ZMod p

variable (fix : ∀ g, tateLine K p g = 1) (hp : (⟨p,Fact.out⟩ : Nat.Primes) ∈ s)
local notation "S" => support K s

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι

include fix in
lemma trivial_action : (LocalCyclic.base K p ι).T = trivR k (G) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  rw [LocalCyclic.line_apply,MonoidHom.comp_apply,fix,one_mul]
  rfl

include fix in
lemma finite_local : Finite (Z (trivR k (G))) := by
  rw [← trivial_action fix ι]
  infer_instance

include fix in
lemma rank_local :
    Module.finrank k (Z (trivR k (G))) = (if p = ℓ then (finPlace K ι).deg else 0) + 2 := by
  rw [← trivial_action fix ι,(LocalCyclic.base K p ι).dim_Z]
  change (if p = ℓ then (localGal K ι).subtype.range.index else 0) + 2 = _
  rw [Subgroup.range_subtype,index_localGal,finrank_localField]

include fix in
lemma rank_point (v : FinPlace K) :
    Module.finrank k (Z (trivR k (localGal K (pointAt v)))) =
      (if p = v.resPrime.val then v.deg else 0) + 2 := by
  rw [rank_local fix,finPlace_pointAt]

variable (K) in
include hp in
lemma degree_sum [Fintype S] :
    (∑ v : S, if p = v.val.resPrime.val then v.val.deg else 0) = Module.finrank ℚ K := by
  let r : Nat.Primes := ⟨p,Fact.out⟩
  let f : S ↪ Place K :=
    ⟨fun v => .fin v.val,fun _ _ h => Subtype.ext (Place.fin.inj h)⟩
  let w : Place K → ℝ := fun v => if v.base = some r then v.weight else 0
  have e : ∑ᶠ v, w v = 1 := Place.sum_weight_base K (some r)
  have sub : Function.support w ⊆ ↑(Finset.univ.map f) := by
    intro v hv
    have h : v.base = some r := by
      by_contra hn
      exact hv (ite_eq_right hn)
    rcases v with u | v
    · cases h
    · have he : v.resPrime = r := Option.some.inj h
      exact Finset.mem_map.mpr ⟨⟨v,show v.resPrime ∈ s by rw [he]; exact hp⟩,
        Finset.mem_univ _,rfl⟩
  rw [finsum_eq_sum_of_support_subset w sub,Finset.sum_map] at e
  have aux (v : S) : w (f v) =
      ((if p = v.val.resPrime.val then v.val.deg else 0 : ℕ) : ℝ) / Module.finrank ℚ K := by
    change (if some v.val.resPrime = some r then (Place.fin v.val).weight else 0) = _
    by_cases he : p = v.val.resPrime.val
    · have h : some v.val.resPrime = some r := congrArg some (Subtype.ext he.symm)
      rw [ite_eq_left he,ite_eq_left h]
      rfl
    · have h : some v.val.resPrime ≠ some r :=
        fun a => he (congrArg Subtype.val (Option.some.inj a)).symm
      rw [ite_eq_right he,ite_eq_right h,
        Nat.cast_zero,zero_div]
  simp_rw [aux] at e
  rw [← Finset.sum_div,div_eq_iff (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'),one_mul] at e
  exact_mod_cast e

include fix hp in
theorem sum_rank_local [Fintype S] (odd : 2 < p) :
    (∑ v : S, Module.finrank k (Z (trivR k (localGal K (pointAt v.val))))) =
      2 * (Nat.card S + Module.finrank ℚ K / 2) := by
  simp_rw [rank_point fix]
  rw [Finset.sum_add_distrib,degree_sum K hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Nat.card_eq_fintype_card,Nat.cast_id]
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [real_zero fix odd] at h
  omega

end ECPoints.Global.Detection

#print axioms ECPoints.Global.Detection.sum_rank_local
