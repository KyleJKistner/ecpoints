import MRField.Radicals
import MRField.Sites
import MRField.Adapted

/-!
# A field and a single simultaneous lifting rule for the product experiment
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Auxiliary
open Local Place Finset IntermediateField Frobenius
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n : ℕ} [NeZero n] {F : Finset Kˣ} {r : Nat.Primes}

variable {ζ : L} {S : Finset (FinPlace K)} {u : Set Nat.Primes}
open Ray

open Primes Prime.PIT
variable {h : K ≤ L} {v : FinPlace K}

structure Setup (h : K ≤ L) (n : ℕ) [NeZero n] where
  S : Finset (FinPlace K)
  u : Set Nat.Primes
  fixed : Reserve n S u
  E : Finset (SUnits K u)
  s : Section S n
  adapted : Adapted s E
  gal : (GKrel K L).Normal
  ζ : L
  primitive : IsPrimitiveRoot ζ n
  safe : ∀ v ∉ S, Clear L v.resPrime
  reads : ∀ g : GK L, ∀ e ∈ E, Symbols.evaluate primitive (inc h) g e.val = 1

theorem Setup.trivial (x : Setup h n) (hn : 1 < n)
    (hv : v ∉ x.S) (a : Letter n v) (ha : preferred n (inc h) v a)
    (y : Idele K) : x.s.lift v a (part x.S y) = 1 := by
  obtain ⟨⟨w,hw,hd⟩,ho⟩ := ha
  have he : w.resPrime = v.resPrime := (FinPlace.resPrime_comap _ _).symm.trans
    (congrArg FinPlace.resPrime hw)
  have hl : w ∈ ones L v.resPrime := mem_filter.mpr
    ⟨mem_pPlaces.mpr (congrArg Subtype.val he),hd⟩
  obtain ⟨e,he'⟩ := Symbols.marking x.primitive (x.fixed.regular.tame v hv)
    hn (NeZero.ne n) (dvd_refl n) (x.safe v hv) ⟨w,hl⟩ hw
  obtain ⟨b,hb⟩ := e.surjective ⟨a,ho⟩
  apply x.adapted.silent hv _ y
  intro z hz
  have h₁ := he' b z.val (at_out x.fixed hv z)
  rw [hb,x.reads _ z hz,one_pow] at h₁
  exact h₁

theorem same_prime (hr : Reserve n S u) (hv : v ∉ S)
    {w : FinPlace K} (hw : w.resPrime = v.resPrime) : w ∉ S := by
  intro ht
  apply hr.out hv
  have hm := in_region.mpr ht
  rw [hr.region_eq,fin_mem_places,hw] at hm
  exact hm

theorem chosen (h : K ≤ M) [(GKrel K M).Normal] (n : ℕ) [NeZero n]
    (D : Finset (FinPlace K)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hl : K ≤ L)
      (x : Setup hl n), M ≤ L ∧ D ⊆ x.S := by
  let m := (discr M).natAbs
  have hn : m ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero _)
  obtain ⟨S,u,hS,hr⟩ := reserve (NeZero.ne n) (D ∪ (finite_wild K hn).toFinset)
  obtain ⟨E,s,hs⟩ := adapted (NeZero.ne n) hr
  let F : Finset Kˣ := insert 1 (E.image Subtype.val)
  obtain ⟨L,hL,hM,hg,hf⟩ := base h n F
  have hl := h.trans hM
  have h₀ : GKrel K L ≤ fixes n F := hf.le.trans inf_le_right
  obtain ⟨ζ,hζ⟩ := contains_primitive hl h₀ (mem_insert_self _ _)
  have hu (v : FinPlace K) (hv : v ∉ S) : Clear L v.resPrime := by
    have hb : Clear M v.resPrime := by
      rw [clear_iff]
      intro hd
      have hx : v.resPrime.val ∣ m := by simpa [m] using Int.natAbs_dvd_natAbs.mpr hd
      exact hv (hS (mem_union_right _ ((finite_wild K hn).mem_toFinset.mpr hx)))
    apply clear h hf hb (hr.regular.tame v hv)
    intro w hw z hz
    rcases mem_insert.mp hz with rfl|hz
    · change Idele.diag (1 : Kˣ) _ ∈ _
      rw [map_one]
      exact Subgroup.one_mem _
    · obtain ⟨e,_,rfl⟩ := mem_image.mp hz
      exact at_out hr (same_prime hr hv hw) e
  refine ⟨L,hL,hl,⟨S,u,hr,E,s,hs,hg,ζ,hζ,hu,?_⟩,hM,subset_union_left.trans hS⟩
  exact fun g e he => silent hl h₀ hζ g _ (mem_insert_of_mem (mem_image_of_mem _ he))

theorem basic (K : IntermediateField ℚ ℂ) [NumberField K] (n : ℕ) [NeZero n] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hl : K ≤ L),
      Nonempty (Setup hl n) := by
  have : (GKrel K K).Normal := by rw [GKrel_self];infer_instance
  obtain ⟨L,hL,hl,x,_⟩ := chosen (le_refl K) n ∅
  exact ⟨L,hL,hl,⟨x⟩⟩

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.basic
#print axioms MRField.Auxiliary.Setup.trivial
