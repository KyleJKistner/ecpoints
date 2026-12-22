import Bridge.PowerPairRedraw
import Selmer.Exposure

/-!
# An interval exchange needs only one usable chart per recorded cell
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Exclusion.Pair.Sites
open Filter Finset
open scoped Topology Classical



open Selmer.Exposure

/-- A single ready witness provides both separation and closure on its
whole cell, including the members that lack their own chart. -/
structure SwapFrame (A I V : Type) where
  tag : A → I
  entry : A → ℕ → V
  ready : A → Prop
  mask : I → ℕ → Bool
  separate : ∀ (r : A), ready r → ∀ x y, tag x = tag r → tag y = tag r → entry x = entry y → x = y
  complete : ∀ (r : A), ready r → ∀ x y, tag x = tag r → tag y = tag r →
    ∃ z, tag z = tag r ∧ entry z = pick (mask (tag r)) (entry x) (entry y)

namespace SwapFrame

variable {A I V : Type} (F : SwapFrame A I V)

def openCell (i : I) : Prop := ∃ r, F.tag r = i ∧ F.ready r

def enabled (x y : A) : Prop := F.tag y = F.tag x ∧ F.openCell (F.tag x)

variable {F} {x y z : A}

theorem enabled.symm (h : F.enabled x y) : F.enabled y x :=
  ⟨h.1.symm,h.1.symm ▸ h.2⟩

theorem enabled.unique (h : F.enabled x y) {u v : A} (hu : F.tag u = F.tag x)
    (hv : F.tag v = F.tag x) (e : F.entry u = F.entry v) : u = v := by
  obtain ⟨r,hr,ready⟩ := h.2
  exact F.separate r ready u v (hu.trans hr.symm) (hv.trans hr.symm) e

/-- Both directions use a chart chosen by the common tag alone. -/
theorem enabled.exists (h : F.enabled x y) :
    ∃ u, F.tag u = F.tag x ∧ F.entry u = pick (F.mask (F.tag x)) (F.entry x) (F.entry y) := by
  let r := Classical.choose h.2
  have hr : F.tag r = F.tag x ∧ F.ready r := Classical.choose_spec h.2
  obtain ⟨u,hu,he⟩ := F.complete r hr.2 x y hr.1.symm (h.1.trans hr.1.symm)
  rw [hr.1] at he
  exact ⟨u,hu.trans hr.1,he⟩

variable (F)

def mix (x y : A) : A :=
  if h : F.enabled x y then Classical.choose h.exists else x

theorem mix_tag (x y : A) : F.tag (F.mix x y) = F.tag x := by
  unfold mix
  split
  next h => exact (Classical.choose_spec h.exists).1
  next => rfl

theorem mix_off (h : ¬ F.enabled x y) : F.mix x y = x := dite_eq_right h

variable {F}

theorem enabled.entries (h : F.enabled x y) :
    F.entry (F.mix x y) = pick (F.mask (F.tag x)) (F.entry x) (F.entry y) := by
  rw [mix,dite_eq_left h]
  exact (Classical.choose_spec h.exists).2

theorem enabled.eq_mix (h : F.enabled x y) (hz : F.tag z = F.tag x)
    (e : F.entry z = pick (F.mask (F.tag x)) (F.entry x) (F.entry y)) :
    F.mix x y = z := h.unique (F.mix_tag _ _) hz (h.entries.trans e.symm)

theorem enabled.mix (h : F.enabled x y) : F.enabled (F.mix x y) (F.mix y x) := by
  unfold enabled
  rwa [mix_tag,mix_tag]

variable (F)

theorem twice (x y : A) : F.mix (F.mix x y) (F.mix y x) = x := by
  by_cases h : F.enabled x y
  · apply h.unique (u := F.mix (F.mix x y) (F.mix y x)) (v := x)
      ((F.mix_tag _ _).trans (F.mix_tag _ _)) rfl
    rw [h.mix.entries,mix_tag,h.entries,h.symm.entries,h.1]
    funext i
    cases e : F.mask (F.tag x) i <;> simp [pick,e]
  · have h' : ¬ F.enabled y x := fun e => h e.symm
    rw [F.mix_off h,F.mix_off h',F.mix_off h]

def swapPair (z : A × A) : A × A := (F.mix z.1 z.2,F.mix z.2 z.1)

theorem involutive : Function.Involutive F.swapPair :=
  fun z => Prod.ext (F.twice z.1 z.2) (F.twice z.2 z.1)

def perm : Equiv.Perm (A × A) := F.involutive.toPerm _

theorem tags (z : A × A) :
    F.tag (F.perm z).1 = F.tag z.1 ∧ F.tag (F.perm z).2 = F.tag z.2 :=
  ⟨F.mix_tag _ _,F.mix_tag _ _⟩

theorem identity {z : A × A} (h : ¬ F.enabled z.1 z.2) : F.perm z = z :=
  Prod.ext (F.mix_off h) (F.mix_off (fun e => h e.symm))

theorem preserves [Fintype A] (z : A × A) : redraw F.tag (F.perm z) = redraw F.tag z := by
  rw [redraw,redraw,(F.tags z).1,(F.tags z).2]

end SwapFrame

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.SwapFrame.enabled.exists
#print axioms ECPoints.Exclusion.Pair.Sites.SwapFrame.mix_tag
#print axioms ECPoints.Exclusion.Pair.Sites.SwapFrame.twice
#print axioms ECPoints.Exclusion.Pair.Sites.SwapFrame.tags
#print axioms ECPoints.Exclusion.Pair.Sites.SwapFrame.identity
#print axioms ECPoints.Exclusion.Pair.Sites.SwapFrame.preserves
