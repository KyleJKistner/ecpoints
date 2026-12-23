import MRField.Words

/-!
# A word as a set of named letters
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

variable {L : V → Type}

namespace Word

def atSite (x : Word L) (v : x.1) : Σ v, L v := ⟨v.val,x.2 v⟩

def graph (x : Word L) : Finset (Σ v, L v) :=
  x.1.attach.image (atSite x)

theorem mem_graph (x : Word L) (a : Σ v, L v) :
    a ∈ graph x ↔ ∃ v : x.1, atSite x v = a := by
  simp [graph]

theorem attached (x : Word L) (v : x.1) : atSite x v ∈ graph x :=
  (mem_graph _ _).mpr ⟨v,rfl⟩

theorem supp (x : Word L) (a : Σ v, L v) (ha : a ∈ graph x) : a.1 ∈ x.1 := by
  obtain ⟨v,rfl⟩ := (mem_graph _ _).mp ha
  exact v.prop

theorem projected (x : Word L) : (graph x).image Sigma.fst = x.1 := by
  ext v
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact supp x _ ha
  · intro h
    exact mem_image.mpr ⟨_,attached x ⟨v,h⟩,rfl⟩

theorem distinct (x : Word L) : Set.InjOn Sigma.fst (graph x : Set (Σ v, L v)) := by
  intro a ha b hb h
  obtain ⟨i,rfl⟩ := (mem_graph _ _).mp ha
  obtain ⟨j,rfl⟩ := (mem_graph _ _).mp hb
  exact congrArg (atSite x) (Subtype.ext h)

theorem injective : Function.Injective (graph (L := L)) := by
  rintro ⟨s,f⟩ ⟨t,g⟩ h
  have he : s = t := by
    simpa only [projected] using congrArg (fun d => image Sigma.fst d) h
  subst t
  congr 1
  funext i
  have h₁ := attached (L := L) ⟨s,f⟩ i
  rw [h] at h₁
  have h₂ := distinct (L := L) ⟨s,g⟩ h₁ (attached _ i) rfl
  exact eq_of_heq (Sigma.mk.inj h₂).2

theorem realize (T : Finset (Σ v, L v)) (ht : Set.InjOn Sigma.fst (T : Set (Σ v, L v))) :
    ∃ x : Word L, graph x = T := by
  let s := T.image Sigma.fst
  have hex (i : s) : ∃ a : L i.val, (⟨i.val,a⟩ : Σ v, L v) ∈ T := by
    obtain ⟨⟨v,a⟩,h,e⟩ := mem_image.mp i.prop
    cases i with
    | mk w hw =>
      dsimp only at *
      subst w
      exact ⟨a,h⟩
  choose f hf using hex
  let x : Word L := ⟨s,f⟩
  refine ⟨x,?_⟩
  ext a
  rw [mem_graph]
  constructor
  · rintro ⟨v,rfl⟩
    exact hf v
  · intro ha
    let i : s := ⟨a.fst,mem_image_of_mem _ ha⟩
    exact ⟨i,ht (hf i) ha rfl⟩

theorem value (x : Word L) (q : V → ℝ) :
    ∏ a ∈ graph x, q a.1 = val q x.1 := by
  rw [← prod_image (distinct x),projected,val]

theorem length (x : Word L) : (graph x).card = x.1.card := by
  rw [← card_image_of_injOn (distinct x),projected]

end Word
end MRField.Euler
#print axioms MRField.Euler.Word.realize
