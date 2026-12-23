import MRField.Tame

/-!
# Comparing whole conductors to the product outside a fixed finite set

There is a fixed integer B ≥ 1 for the entire family of characters
killed by n. It absorbs all wild conductor powers.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem finite_wild (K : Type) [Field K] [NumberField K] (hn : n ≠ 0) :
    {v : FinPlace K | v.resPrime.val ∣ n}.Finite := by
  apply (n.divisors.finite_toSet.biUnion (fun p _ => FinPlace.finite_resPrime K p)).subset
  intro v hv
  exact Set.mem_biUnion (Nat.mem_divisors.mpr ⟨hv,hn⟩) rfl

theorem uniform_depth (hn : n ≠ 0) (v : FinPlace K) :
    ∃ d : ℕ, ∀ ψ : Hecke K, ψ ^ n = 1 → Cond.depth ψ v ≤ d := by
  have op := Units.isOpenEmbedding_val.isOpenMap _ (local_open hn v.place)
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp op 1 ⟨1,(powers _ n).one_mem,rfl⟩
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ v.one_lt_step)
  refine ⟨r+1,fun ψ hψ => (Cond.spec _ _).mpr ?_⟩
  intro x _ hx
  obtain ⟨y,hy,he⟩ := h (show x.val ∈ Metric.ball 1 ε by
    rw [Metric.mem_ball,dist_eq_norm]
    exact lt_trans hx hr)
  obtain ⟨z,hz⟩ := (show x ∈ powers _ n from (Units.ext he : y = x) ▸ hy)
  rw [← show z ^ n = _ from hz,map_pow,← Char.pow_apply,← Hecke.component_pow,hψ]
  rfl

structure Regular (n : ℕ) (S : Finset (FinPlace K)) : Prop where
  good : Good S n
  tame : ∀ v ∉ S, ¬ v.resPrime.val ∣ n

theorem regular (K : Type) [Field K] [NumberField K] (hn : n ≠ 0) :
    ∃ S : Finset (FinPlace K), Regular n S := by
  obtain ⟨S,hs⟩ := exists_good K hn
  exact ⟨S ∪ (finite_wild K hn).toFinset,hs.mono subset_union_left,
    fun v h hv => h (mem_union.mpr (.inr ((finite_wild K hn).mem_toFinset.mpr hv)))⟩

theorem Regular.mono {S T : Finset (FinPlace K)} (h : Regular n S) (hst : S ⊆ T) :
    Regular n T :=
  ⟨h.good.mono hst,fun _ hv => h.tame _ (mt (@hst _) hv)⟩

theorem common (K : Type) [Field K] [NumberField K] {m : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∃ S : Finset (FinPlace K), Regular m S ∧ Regular n S := by
  obtain ⟨S,hs⟩ := regular K hm
  obtain ⟨T,ht⟩ := regular K hn
  exact ⟨S ∪ T,hs.mono subset_union_left,ht.mono subset_union_right⟩

def norm (T : Finset (FinPlace K)) := ∏ v ∈ T, v.asIdeal.absNorm

theorem formula {S : Finset (FinPlace K)} (hs : Regular n S) (ψ : Hecke K) (hψ : ψ ^ n = 1) :
    Cond.size ψ = norm (Cond.ram ψ \ S) * ∏ v ∈ S, v.asIdeal.absNorm ^ Cond.depth ψ v := by
  rw [Cond.expand ψ (Cond.ram ψ ∪ S) subset_union_left,
    ← Finset.sdiff_union_self_eq_union, prod_union sdiff_disjoint]
  congr 1
  apply prod_congr rfl
  intro v hv
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
  have e : Cond.depth ψ v = 1 :=
    le_antisymm (Tame.depth v (hs.tame v hb) ψ hψ) ((Cond.positive ψ v).mpr ha)
  rw [e,pow_one]

theorem cutoff {S : Finset (FinPlace K)} (hs : Regular n S) (hn : n ≠ 0) :
    ∃ B : ℕ, 0 < B ∧ ∀ ψ : Hecke K, ψ ^ n = 1 →
      norm (Cond.ram ψ \ S) ≤ Cond.size ψ ∧
      Cond.size ψ ≤ norm (Cond.ram ψ \ S) * B := by
  choose d hd using uniform_depth (K := K) hn
  refine ⟨∏ v ∈ S, v.asIdeal.absNorm ^ d v, prod_pos (fun v _ => pow_pos (Cond.qpos v) _),?_⟩
  intro ψ hψ
  rw [formula hs ψ hψ]
  exact ⟨Nat.le_mul_of_pos_right _ (prod_pos (fun v _ => pow_pos (Cond.qpos v) _)),
    Nat.mul_le_mul_left _ (Finset.prod_le_prod fun v _ =>
      Nat.pow_le_pow_right (Cond.qpos v) (hd v ψ hψ))⟩

end Ray
end MRField
#print axioms MRField.Ray.cutoff
