import MRChecks.SpanSupport

/-!
# Replacing the anchors with two new alternatives

The three options in a variable direction are the original anchor
(none) and two replacements (some false, some true). A copy of the
entire grid supplies its values at a single group element. The
normalization in the chosen slot must use the same denominator in
each copy and in the new face.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Replacement
open MRChecks.Differences
variable {T M N : Type} [DecidableEq T] [AddCommGroup M] [AddCommGroup N]

def lift (z : T → Bool) : T → Option Bool := some ∘ z

theorem update (z : T → Bool) (i : T) (b : Bool) :
    lift (Function.update z i b) = Function.update (lift z) i (some b) := by
  funext j
  by_cases h : j = i <;> simp [h,lift]

theorem natural (a x : T → Bool) (l : List T) (f : (T → Option Bool) → M) :
    delta a l (f ∘ lift) x = delta (lift a) l f (lift x) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have e : one a i (f ∘ lift) = (one (lift a) i f) ∘ lift := by
      funext y
      simp only [one,Function.comp_apply,update]
      rfl
    rw [delta,delta,e,ih]

theorem through (a x : T → Bool) (l : List T) (f : (T → Bool) → M) (d : M →+ N) :
    d (delta a l f x) = delta a l (d ∘ f) x := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have e : one a i (d ∘ f) = d ∘ (one a i f) := by
      funext y
      simp only [one,Function.comp_apply,map_sub]
    rw [delta,delta,e,ih]

theorem identical (a x : T → Bool) (l : List T) (hl : l.Nodup)
    (f : (T → Option Bool) → M) (scale : M →+ M) (reg : Function.Injective scale)
    (v : (T → Bool) → M) (w : M)
    (old : ∀ z ∈ corners a x l, scale (v z) = delta (fun _ => none) l f (lift z))
    (new : scale w = delta (lift a) l f (lift x)) : delta a l v x = w := by
  apply reg
  rw [through,new]
  have eq : ∀ z ∈ corners a x l, (scale ∘ v) z =
      (delta (fun _ => none) l f ∘ lift) z := old
  rw [delta_on_corners a x l _ _ eq,natural,reanchor _ _ l hl]

variable {ι S V K : Type} [DecidableEq ι] [Field K] [AddCommGroup V] [Module K V]
    (tags : S → Finset (Relabel.Tag ι)) (J : Submodule K (S → V)) (j : S) (v : V)

abbrev lo : Relabel.Tag ι → Bool := fun _ => false
abbrev hi : Relabel.Tag ι → Bool := fun _ => true

structure Raw where
  W : Type
  [add : AddCommGroup W]
  scale : W →+ W
  reg : Function.Injective scale
  reduce : W →+ V
  point : (Relabel.Tag ι → Option Bool) → W
  joint : (Relabel.Tag ι → Bool) → S → V
  member : ∀ z ∈ corners lo hi (tags j).toList, joint z ∈ J
  misses : ∀ i t, t ∉ tags i → Misses t (fun z => joint z i)
  old : (Relabel.Tag ι → Bool) → W
  new : W
  old_eq : ∀ z ∈ corners lo hi (tags j).toList,
    scale (old z) = delta (fun _ => none) (tags j).toList point (lift z)
  new_eq : scale new = delta (lift lo) (tags j).toList point (lift hi)
  old_val : ∀ z ∈ corners lo hi (tags j).toList, joint z j = reduce (old z)
  new_val : v = reduce new

attribute [instance] Raw.add

theorem extract (h : Raw tags J j v) : SpanSupport.Extracts tags J j v := by
  refine ⟨h.joint,h.member,h.misses,?_⟩
  have old : ∀ z ∈ corners lo hi (tags j).toList, h.joint z j = (h.reduce ∘ h.old) z :=
    h.old_val
  rw [delta_on_corners lo hi _ (fun z => h.joint z j) _ old,← through,
    identical lo hi _ (tags j).nodup_toList h.point h.scale h.reg h.old h.new h.old_eq h.new_eq]
  exact h.new_val.symm

end MRChecks.Replacement
#print axioms MRChecks.Replacement.identical
#print axioms MRChecks.Replacement.extract
