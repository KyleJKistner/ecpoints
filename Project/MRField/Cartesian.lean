import MRField.WordGraph

/-!
# Exact products of options in prescribed slots

The only requirement on the slots is that realizations of different
slots cannot have the same underlying site.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

variable {L : V → Type}
variable {κ : Type} (tag : (Σ v, L v) → κ) (ok : (Σ v, L v) → Prop)
  (T : Finset κ)
namespace Word


def key (x : Word L) := (graph x).image tag

theorem mem_key {x : Word L} {k : κ} :
    k ∈ key tag x ↔ ∃ a ∈ graph x, tag a = k := mem_image

theorem key_val {x : Word L} (h : Set.InjOn tag (graph x)) (f : κ → ℝ) :
    val f (key tag x) = ∏ a ∈ graph x, f (tag a) := prod_image h

theorem key_card {x : Word L} (h : Set.InjOn tag (graph x)) :
    (key tag x).card = x.1.card := (card_image_of_injOn h).trans (length x)

theorem key_sum {x : Word L} (h : Set.InjOn tag (graph x)) (f : κ → ℝ) :
    ∑ k ∈ key tag x, f k = ∑ v : x.1, f (tag (atSite x v)) := by
  rw [key,sum_image h,graph,sum_image (by
      intro i _ j _ he
      exact Subtype.ext (congrArg Sigma.fst he)),Finset.attach_eq_univ]

def Frame (x : Word L) : Prop :=
  key tag x = T ∧ Set.InjOn tag (graph x) ∧ ∀ a ∈ graph x, ok a

def Separate : Prop :=
  ∀ a b, ok a → ok b → tag a ∈ T → tag b ∈ T → a.1 = b.1 → tag a = tag b

def option (t : κ) := {a : (Σ v, L v) // tag a = t ∧ ok a}

abbrev Choices := (t : T) → option tag ok t.val

variable {tag ok T}

def gather (z : Choices tag ok T) := T.attach.image (fun t => (z t).val)

theorem mem_gather (z : Choices tag ok T) (a) :
    a ∈ gather z ↔ ∃ t, (z t).val = a := by simp [gather]

theorem in_gather (z : Choices tag ok T) (t) : (z t).val ∈ gather z :=
  (mem_gather _ _).mpr ⟨t,rfl⟩

theorem gather_injective : Function.Injective (gather (T := T) (tag := tag) (ok := ok)) := by
  intro z w h
  funext t
  have hz := in_gather z t
  rw [h,mem_gather] at hz
  obtain ⟨u,hu⟩ := hz
  have e : u = t := Subtype.ext (by
    rw [← (z t).prop.1,← hu,(w u).prop.1])
  subst u
  exact Subtype.ext hu.symm

theorem realize_frame (hs : Separate tag ok T) (z : Choices tag ok T) :
    ∃ x : Word L, Frame tag ok T x ∧ graph x = gather z := by
  have eq (t u : T) (h : tag (z t).val = tag (z u).val) : t = u :=
    Subtype.ext ((z t).prop.1.symm.trans (h.trans (z u).prop.1))
  have mem (t : T) : tag (z t).val ∈ T := (z t).prop.1.symm ▸ t.prop
  have h : Set.InjOn Sigma.fst (gather z : Set (Σ v, L v)) := by
    intro a ha b hb he
    obtain ⟨t,rfl⟩ := (mem_gather _ _).mp ha
    obtain ⟨u,rfl⟩ := (mem_gather _ _).mp hb
    rw [eq t u (hs _ _ (z t).prop.2 (z u).prop.2 (mem t) (mem u) he)]
  obtain ⟨x,hx⟩ := realize _ h
  refine ⟨x,?_,hx⟩
  rw [Frame,key,hx]
  refine ⟨?_,?_,?_⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      obtain ⟨u,rfl⟩ := (mem_gather _ _).mp ha
      exact mem u
    · intro ht
      exact mem_image.mpr ⟨_,in_gather z ⟨t,ht⟩,(z ⟨t,ht⟩).prop.1⟩
  · intro a ha b hb he
    obtain ⟨t,rfl⟩ := (mem_gather _ _).mp ha
    obtain ⟨u,rfl⟩ := (mem_gather _ _).mp hb
    rw [eq t u he]
  · intro a ha
    obtain ⟨t,rfl⟩ := (mem_gather _ _).mp ha
    exact (z t).prop.2

theorem offers {x : Word L} (h : Frame tag ok T x) :
    ∃ z : Choices tag ok T, gather z = graph x := by
  have he (t : T) : ∃ a ∈ graph x, tag a = t.val :=
    mem_image.mp (show t.val ∈ key tag x by rw [h.1]; exact t.prop)
  choose f hf using he
  let z : Choices tag ok T := fun t => ⟨f t,(hf t).2,h.2.2 _ (hf t).1⟩
  refine ⟨z,?_⟩
  ext a
  rw [mem_gather]
  constructor
  · rintro ⟨t,rfl⟩
    exact (hf t).1
  · intro ha
    let t : T := ⟨tag a,by rw [← h.1]; exact mem_image_of_mem tag ha⟩
    exact ⟨t,h.2.1 (hf t).1 ha (hf t).2⟩

def product (hs : Separate tag ok T) :
    Choices tag ok T ≃ {x : Word L // Frame tag ok T x} where
  toFun z := ⟨_,(realize_frame hs z).choose_spec.1⟩
  invFun x := (offers x.prop).choose
  left_inv z := by
    apply gather_injective
    exact (offers (realize_frame hs z).choose_spec.1).choose_spec.trans (realize_frame hs z).choose_spec.2
  right_inv x := by
    apply Subtype.ext
    apply injective
    exact (realize_frame hs _).choose_spec.2.trans (offers x.prop).choose_spec

theorem product_graph (hs : Separate tag ok T) (z : Choices tag ok T) :
    graph (product hs z).val = gather z := (realize_frame hs z).choose_spec.2

end Word
end MRField.Euler
#print axioms MRField.Euler.Word.product
