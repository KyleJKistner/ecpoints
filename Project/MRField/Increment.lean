import MRField.Saturation

/-!
# One new finite-place choice after saturation

The index increment for allowing ramification at a fresh place is
the index of the intersection of local n-th powers with the units.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Place Idele
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {S : Set (Place K)} {v : Place K}

def unit (v : Place K) := (single v).comp v.subgroup.subtype

def choices (n : ℕ) (v : Place K) : ℕ :=
  ((powers v.Completionˣ n).comap v.subgroup.subtype).index

theorem unit_tail (hv : v ∉ S) : (unit v).range ≤ tail S := by
  rintro _ ⟨y,rfl⟩
  change single v y.val ∈ tail S
  rw [mem_tail_iff]
  constructor
  · intro w
    by_cases e : w = v
    · subst w
      rw [single_same]
      exact y.property
    rw [single_ne e]
    exact Subgroup.one_mem _
  intro w hw
  exact single_ne (show w ≠ v by rintro rfl; exact hv hw) _

theorem decompose (hv : v ∉ S) :
    tail S = tail (insert v S) ⊔ (unit v).range := by
  apply le_antisymm _ (sup_le (tail_anti (Set.subset_insert v S)) (unit_tail hv))
  intro x hx
  let y : v.subgroup := ⟨x v,(mem_tail_iff.mp hx).1 v⟩
  have hy : unit v y ∈ tail S := unit_tail hv ⟨y,rfl⟩
  have h := mem_tail_iff.mp ((tail S).div_mem hx hy)
  apply Subgroup.mem_sup.mpr
  refine ⟨x / unit v y, mem_tail_iff.mpr ⟨h.1,?_⟩,_,⟨y,rfl⟩,div_mul_cancel _ _⟩
  rintro w (rfl | hw)
  · change x w / single w (x w) w = 1
    rw [single_same,div_self']
  · exact h.2 _ hw

theorem add_place (hv : v ∉ S) :
    ray (insert v S) n ⊔ (unit v).range = ray S n := by
  unfold ray
  rw [decompose hv]
  ac_rfl

theorem strip (hs : S.Finite) (sat : Saturated S n) (hv : v ∉ S) :
    (ray (insert v S) n).comap (unit v) =
      (powers v.Completionˣ n).comap v.subgroup.subtype := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,_,⟨a,rfl⟩,e⟩ := Subgroup.mem_sup.mp
      (show unit v y ∈ raw (insert v S) n ⊔ diag.range from hy)
    have h₁ : diag a ∈ raw S n := by
      have hx' : x ∈ raw S n := raw_anti (Set.subset_insert _ _) hx
      exact ((raw S n).mul_mem_cancel_left hx').mp
        (e.symm ▸ Subgroup.mem_sup_left (unit_tail hv ⟨y,rfl⟩))
    have hr : unit v y ∈ raw (insert v S) n :=
      e ▸ (raw (insert v S) n).mul_mem hx (sat _ (hs.insert _) _ h₁)
    obtain ⟨t,ht,_,⟨b,rfl⟩,eq⟩ := Subgroup.mem_sup.mp hr
    have ev := congrArg (Idele.eval v) eq
    change t v * b v ^ n = single v y.val v at ev
    rw [(mem_tail_iff.mp ht).2 v (Set.mem_insert _ _),one_mul,single_same] at ev
    exact ⟨b v,ev⟩
  · rintro ⟨b,e⟩
    change b ^ n = y.val at e
    change single v y.val ∈ ray (insert v S) n
    rw [← e, map_pow]
    exact Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨_,rfl⟩)

theorem increment (hs : S.Finite) (sat : Saturated S n) (hv : v ∉ S) :
    (ray (insert v S) n).index = choices n v * (ray S n).index := by
  have h : ray (insert v S) n ≤ ray S n := le_sup_left.trans (add_place hv).le
  rw [← Subgroup.relIndex_mul_index h]
  congr 1
  rw [← add_place hv,Subgroup.relIndex_sup_left,← Subgroup.index_comap,strip hs sat hv]
  rfl

end Ray
end MRField
#print axioms MRField.Ray.increment
