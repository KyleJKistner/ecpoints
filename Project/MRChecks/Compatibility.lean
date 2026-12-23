import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Hom.Basic

/-!
# A fixed set of primes for the S-unit equations

At prime i, A i is its group of allowed local characters and r i
restricts a character to the S-units, with values in a fixed finite
abelian group H. There is a single finite set of places on which
every attainable reading can be realized. A correction leaves all
labels off that set unchanged, so the height cost is a fixed factor.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Compatibility
open Finset
open scoped BigOperators

variable {I H : Type} {A : I → Type} [∀ i, AddCommGroup (A i)]
    [AddCommGroup H] (r : ∀ i, A i →+ H)

def possible (z : H) : Prop :=
  ∃ (s : Finset I) (a : ∀ i, A i), ∑ i ∈ s, r i (a i) = z

theorem raise (s t : Finset I) (sub : s ⊆ t) (a : ∀ i, A i) :
    ∃ b : ∀ i, A i, ∑ i ∈ t, r i (b i) = ∑ i ∈ s, r i (a i) := by
  classical
  let b (i : I) : A i := if i ∈ s then a i else 0
  refine ⟨b,?_⟩
  rw [← sum_subset sub (f := fun i => r i (b i)) (fun i _ hi => by simp [b,hi])]
  apply sum_congr rfl
  intro i hi
  simp [b,hi]

theorem difference {u v : H} (hu : possible r u) (hv : possible r v) :
    possible r (u-v) := by
  classical
  obtain ⟨s,a,rfl⟩ := hu
  obtain ⟨t,b,rfl⟩ := hv
  obtain ⟨a',ha⟩ := raise r s (s ∪ t) subset_union_left a
  obtain ⟨b',hb⟩ := raise r t (s ∪ t) subset_union_right b
  exact ⟨s ∪ t,fun i => a' i - b' i,by simp_rw [map_sub,sum_sub_distrib,ha,hb]⟩

/-- The zero target for complete splitting is always attainable. -/
theorem trivial : possible r 0 := ⟨∅,fun _ => 0,by simp⟩

variable [Finite H]

theorem reserve :
    ∃ s : Finset I, ∀ z, possible r z → ∃ b : ∀ i, A i, ∑ i ∈ s, r i (b i) = z := by
  classical
  let T := {z : H // possible r z}
  let _ := Fintype.ofFinite T
  choose t a ht using (fun z : T => z.property)
  let s := univ.biUnion t
  refine ⟨s,?_⟩
  intro z hz
  let u : T := ⟨z,hz⟩
  obtain ⟨b,hb⟩ := raise r (t u) s
    (fun i hi => mem_biUnion.mpr ⟨u,mem_univ _,hi⟩) (a u)
  exact ⟨b,hb.trans (ht u)⟩

variable [DecidableEq I]

omit [Finite H] in
theorem repair (s : Finset I)
    (can : ∀ z, possible r z → ∃ b : ∀ i, A i, ∑ i ∈ s, r i (b i) = z)
    {z : H} (ok : possible r z) (t : Finset I) (dis : Disjoint t s) (a : ∀ i, A i) :
    ∃ b : ∀ i, A i, (∀ i ∉ s, b i = a i) ∧ (∑ i ∈ t ∪ s, r i (b i)) = z := by
  obtain ⟨c,hc⟩ := can _ (difference r ok
    (show possible r (∑ i ∈ t, r i (a i)) from ⟨t,a,rfl⟩))
  let b (i : I) : A i := if i ∈ s then c i else a i
  refine ⟨b,fun i hi => ite_eq_right hi,?_⟩
  have keep : (∑ i ∈ t, r i (b i)) = ∑ i ∈ t, r i (a i) := by
    refine sum_congr rfl fun i hi => ?_
    simp [b,disjoint_left.mp dis hi]
  have change : (∑ i ∈ s, r i (b i)) = ∑ i ∈ s, r i (c i) :=
    sum_congr rfl fun i hi => by simp [b,hi]
  rw [sum_union dis,keep,change,hc,add_sub_cancel]

/-- Input labels vanish away from the specified supports. If they
already generate the target, they still do after the correction. -/
theorem inject {z : H} (ok : possible r z)
    (N : I → ℝ) (cost : ∀ i, A i → ℝ)
    (pos : ∀ i a, 0 ≤ cost i a) (cap : ∀ i a, cost i a ≤ N i) :
    ∃ s : Finset I, ∀ (X : Type) (t : X → Finset I) (a : X → ∀ i, A i),
      (∀ x, Disjoint (t x) s) → (∀ x i, i ∉ t x → a x i = 0) →
      Function.Injective a →
      ∃ b : X → ∀ i, A i, Function.Injective b ∧
        ∀ x, (∀ i ∉ s, b x i = a x i) ∧
          (∑ i ∈ t x ∪ s, r i (b x i)) = z ∧
          (∏ i ∈ t x ∪ s, cost i (b x i)) ≤
            (∏ i ∈ t x, cost i (a x i)) * ∏ i ∈ s, N i := by
  obtain ⟨s,can⟩ := reserve r
  refine ⟨s,?_⟩
  intro X t a dis away inj
  choose b hb hz using fun x => repair r s can ok (t x) (dis x) (a x)
  refine ⟨b,?_,?_⟩
  · intro x y e
    apply inj
    funext i
    by_cases hi : i ∈ s
    · rw [away x _ (disjoint_right.mp (dis x) hi),away y _ (disjoint_right.mp (dis y) hi)]
    · rw [← hb x i hi,e,hb y i hi]
  · intro x
    refine ⟨hb x,hz x,?_⟩
    rw [prod_union (dis x)]
    have keep : (∏ i ∈ t x, cost i (b x i)) = ∏ i ∈ t x, cost i (a x i) :=
      prod_congr rfl fun i hi => by rw [hb x i (disjoint_left.mp (dis x) hi)]
    rw [keep]
    exact mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun i _ => pos i _) (fun i _ => cap i _))
      (prod_nonneg (fun i _ => pos i _))

end MRChecks.Compatibility
#print axioms MRChecks.Compatibility.inject
