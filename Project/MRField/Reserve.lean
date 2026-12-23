import MRField.Extend

/-!
# Fixing a finite set at which the class group clears
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place Idele
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
  {S D : Finset (FinPlace K)} {v : FinPlace K}

variable {u : Set Nat.Primes} {ψ : Hecke K} {x : Idele K}

structure Reserve (n : ℕ) (S : Finset (FinPlace K)) (u : Set Nat.Primes) : Prop where
  finite : u.Finite
  clear : Clears K u
  region_eq : region S = places K u
  regular : Regular n S

theorem reserve (hn : n ≠ 0) (D : Finset (FinPlace K)) :
    ∃ (S : Finset (FinPlace K)) (u : Set Nat.Primes), D ⊆ S ∧ Reserve n S u := by
  obtain ⟨S,hs⟩ := regular K hn
  obtain ⟨r,hr,hc⟩ := exists_clears (K := K)
  obtain ⟨t,ht,he⟩ := exists_places (finite_region (S ∪ D))
  let u := r ∪ t
  have hu : u.Finite := hr.union ht
  have hi : Function.Injective (Place.fin (K := K)) := fun _ _ e => Place.fin.inj e
  let U := ((places_finite (K := K) hu).preimage hi.injOn).toFinset
  have spec (v : FinPlace K) : v ∈ U ↔ Place.fin v ∈ places K u :=
    ((places_finite hu).preimage hi.injOn).mem_toFinset
  have h : S ∪ D ⊆ U := fun _ hv =>
    (spec _).mpr (places_mono Set.subset_union_right (he (in_region.mpr hv)))
  refine ⟨U,u,subset_union_right.trans h,hu,hc.mono Set.subset_union_left,?_,
    hs.mono (subset_union_left.trans h)⟩
  ext w
  cases w with
  | inf w => exact iff_of_true (.inl ⟨w,rfl⟩) (inf_mem_places w)
  | fin w => exact in_region.trans (spec w)

theorem Reserve.out (hr : Reserve n S u) (hv : v ∉ S) : v.place ∉ places K u :=
  fun h => hv (in_region.mp (hr.region_eq.symm ▸ h))

def part (S : Finset (FinPlace K)) : Idele K →* Idele K :=
  (packs (region S) (finite_region S)).comp (block (region S))

theorem continuous_part (S : Finset (FinPlace K)) : Continuous (part S) :=
  (continuous_packs (finite_region S)).comp (continuous_block _)

theorem part_in (x : Idele K) {w : Place K} (hw : w ∈ region S) :
    part S x w = x w := packs_of_mem (finite_region S) (block (region S) x) hw

theorem part_out (x : Idele K) {w : Place K} (hw : w ∉ region S) :
    part S x w = 1 := packs_of_notMem (finite_region S) (block (region S) x) hw

theorem part_tail (h : x ∈ tail (region S)) : part S x = 1 := by
  apply Idele.ext
  intro w
  by_cases hw : w ∈ region S
  · exact (part_in x hw).trans ((mem_tail_iff.mp h).2 w hw)
  exact part_out x hw

theorem part_level (x : Idele K) : part S x ∈ level (region S) :=
  mem_level.mpr fun w hw => by rw [part_out _ hw]; exact Subgroup.one_mem _

theorem part_apply {w : Place K}
    (hw : w ∈ region S) (a : w.Completionˣ) :
    part S (single w a) = single w a := by
  apply Idele.ext
  intro t
  by_cases ht : t ∈ region S
  · exact part_in _ ht
  rw [part_out _ ht,single_ne (by rintro rfl; contradiction)]

theorem one_outside (hv : v ∉ S) (hψ : ψ ∈ allowed (insert v S) n)
    (hx : x ∈ level (region S)) :
    ψ x = ψ (part S x) * reading v ψ
      ⟨x v.place,mem_level.mp hx v.place (mt in_region.mp hv)⟩ := by
  have h₁ : v.place ∉ region S := mt in_region.mp hv
  let a : v.place.subgroup := ⟨x v.place, mem_level.mp hx v.place h₁⟩
  have ht : x / part S x ∈ tail (region S) := div_packs_block_mem_tail (finite_region S) hx
  have ht' : x / part S x / unit v.place a ∈ tail (region (insert v S)) := by
    rw [region_insert]
    have hu := unit_tail h₁ (show unit v.place a ∈ (unit v.place).range from ⟨_,rfl⟩)
    have hd := mem_tail_iff.mp ((tail (region S)).div_mem ht hu)
    apply mem_tail_iff.mpr
    refine ⟨hd.1,?_⟩
    rintro w (rfl | hw)
    · change x v.place / part S x v.place / single v.place (x v.place) v.place = 1
      rw [single_same,part_out _ h₁,div_one,div_self']
    exact hd.2 w hw
  rw [allowed_eq] at hψ
  have ht'' := (membership ψ _).mp hψ |>.1 ht'
  rw [MonoidHom.mem_ker] at ht''
  change ψ (x / part S x / unit v.place a) = 1 at ht''
  rw [map_div,map_div,div_eq_one_iff_eq (ψ.ne_zero _),div_eq_iff (ψ.ne_zero _)] at ht''
  exact ht''.trans (mul_comm _ _)

end Ray
end MRField
#print axioms MRField.Ray.one_outside
