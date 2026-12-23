import MRField.EndoBound

/-!
# Uniform stabilization of equivalence tests of bounded index
-/
noncomputable section
set_option autoImplicit false
namespace MRField.Isogeny
open scoped Classical
open Finset

variable {G : Type} (R : ℕ → G → G → Prop)

def separate (n : ℕ) (s : Finset G) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, R n x y → x = y

theorem separate.le {n : ℕ} {s : Finset G} (hs : separate R n s)
    {A : Type} [Finite A] (f : G → A) (hf : ∀ x y, f x = f y → R n x y) :
    s.card ≤ Nat.card A := by
  let g : s → A := fun x => f x.val
  have e : Function.Injective g := fun x y h =>
    Subtype.ext (hs _ x.prop _ y.prop (hf _ _ h))
  simpa using Nat.card_le_card_of_injective g e

theorem finite_index (eq : ∀ n, Equivalence (R n))
    (mono : ∀ n m, n ≤ m → ∀ x y, R m x y → R n x y)
    (B : ℕ) (lim : ∀ n s, separate R n s → s.card ≤ B) :
    ∃ n, ∀ x y, R n x y → ∀ m, R m x y := by
  let choices := (range (B+1)).filter (fun d => ∃ n s, separate R n s ∧ s.card = d)
  have mem (n : ℕ) (s : Finset G) (hs : separate R n s) : s.card ∈ choices :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (lim n s hs)),n,s,hs,rfl⟩
  have hn : choices.Nonempty := ⟨_,mem 0 ∅ (by simp [separate])⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image choices id hn
  obtain ⟨n,s,hs,rfl⟩ := (mem_filter.mp hd).2
  have hit (k : ℕ) (hk : n ≤ k) (x : G) : ∃ r ∈ s, R k x r := by
    by_contra! h
    have hx : x ∉ s := fun hi => h x hi ((eq k).refl _)
    have hh : separate R k (insert x s) := by
      intro u hu0 v hv0 huv
      rcases mem_insert.mp hu0 with rfl|hu <;> rcases mem_insert.mp hv0 with rfl|hv
      · rfl
      · exact (h _ hv huv).elim
      · exact (h _ hu ((eq k).symm huv)).elim
      · exact hs _ hu _ hv (mono n k hk _ _ huv)
    have b : (insert x s).card ≤ s.card := hmax _ (mem k _ hh)
    rw [card_insert_of_notMem hx] at b
    omega
  refine ⟨n,?_⟩
  intro x y hxy m
  let k := max n m
  have hn' : n ≤ k := le_max_left _ _
  obtain ⟨u,hu,hxu⟩ := hit k hn' x
  obtain ⟨v,hv,hyv⟩ := hit k hn' y
  have huv := hs _ hu _ hv ((eq n).trans ((eq n).symm (mono n k hn' _ _ hxu))
    ((eq n).trans hxy (mono n k hn' _ _ hyv)))
  subst v
  exact mono m k (le_max_right _ _) _ _ ((eq k).trans hxu ((eq k).symm hyv))

end MRField.Isogeny
#print axioms MRField.Isogeny.finite_index
