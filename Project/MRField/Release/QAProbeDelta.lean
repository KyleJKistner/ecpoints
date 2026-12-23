import MRChecks.Replacement
import MRChecks.Raw

/-! The alternating sum used for arithmetic coefficients agrees with
the ordered differences in the host replacement diagram. The tags in
one active slot must have distinct underlying directions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace QAProbe.Delta
open Finset MRChecks.Differences MRChecks.Raw
variable {ι τ α M : Type} [DecidableEq ι] [DecidableEq τ] [AddCommGroup M]
    (key : τ → ι) (a x : τ → α) (l : List τ)

def corner (S : Finset ι) (t : τ) : α :=
  if t ∈ l ∧ key t ∉ S then a t else x t

theorem head {t : τ} (ht : key t ∉ l.map key) (S : Finset ι) :
    corner key a x (t :: l) (insert (key t) S) = corner key a x l S := by
  funext u
  by_cases e : u = t
  · subst u
    have h : t ∉ l := fun h => ht (List.mem_map_of_mem h)
    simp [corner,h]
  by_cases h : u ∈ l
  · have ne : key u ≠ key t := fun h' => ht (h' ▸ List.mem_map_of_mem h)
    simp [corner,e,h,ne]
  simp [corner,e,h]

theorem tail {t : τ} (S : Finset ι) (hs : key t ∉ S) :
    corner key a x (t :: l) S = Function.update (corner key a x l S) t (a t) := by
  funext u
  by_cases h : u = t
  · subst u; simp [corner,hs]
  simp [corner,h]

theorem bridge (f : (τ → α) → M) (X : Finset ι → M) (hd : (l.map key).Nodup)
    (agree : ∀ S ⊆ l.toFinset.image key, f (corner key a x l S) = X S) :
    delta a l f x = diff X ∅ (l.toFinset.image key) := by
  induction l generalizing f X with
  | nil =>
    have h := agree ∅ (empty_subset _)
    rw [delta,List.toFinset_nil,image_empty,empty_diff]
    have he : corner key a x [] ∅ = x := by funext t; simp [corner]
    rwa [he] at h
  | cons t l ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    have off : key t ∉ l.toFinset.image key := by
      intro h
      obtain ⟨b,hb,he⟩ := mem_image.mp h
      exact hd.1 (List.mem_map.mpr ⟨b,List.mem_toFinset.mp hb,he⟩)
    rw [List.toFinset_cons,image_insert] at agree
    let Y : Finset ι → M := fun S => X (insert (key t) S) - X S
    have next (S) (hs : S ⊆ l.toFinset.image key) :
        one a t f (corner key a x l S) = Y S := by
      have hz : key t ∉ S := notMem_mono hs off
      have a₁ := agree _ (insert_subset_insert (key t) hs)
      have a₂ := agree S (hs.trans (subset_insert _ _))
      rw [head key a x l hd.1] at a₁
      rw [tail key a x l S hz] at a₂
      exact congrArg₂ (· - ·) a₁ a₂
    rw [delta,ih _ Y hd.2 next,List.toFinset_cons,image_insert,step X _ _ _ off]
    simp only [diff,Y,empty_union,insert_union,smul_sub,sum_sub_distrib]

theorem additive {N : Type} [AddCommGroup N] (f : (τ → α) → M) (d : M →+ N) :
    d (delta a l f x) = delta a l (d ∘ f) x := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have h : one a i (d ∘ f) = d ∘ one a i f := by
      funext y
      simp only [one,Function.comp_apply,map_sub]
    rw [delta,delta,h,ih]

end QAProbe.Delta
#print axioms QAProbe.Delta.head
#print axioms QAProbe.Delta.tail
#print axioms QAProbe.Delta.bridge
#print axioms QAProbe.Delta.additive
