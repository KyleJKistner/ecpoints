import MRChecks.Fresh
import MRChecks.Twin

/-!
# A common indexing of the stabilized spaces and the finite field test

The two labels are the two nonanchor choices after doubling. An active
slot is the graph of a choice restricted to a subset of the remaining
directions. All inactive slots have zero space. The signed form is
constructed from the evaluation used to select the two blocks.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Layout
open Finset MRChecks.Directions MRChecks.Scored Submodule

variable {k p : ℕ} [Fact p.Prime] {L : Type}

abbrev Slots (k : ℕ) := Slot (Fin k) Bool

structure Plan (p k : ℕ) [Fact p.Prime] (L : Type) where
  V : Type
  W : Type
  [av : AddCommGroup V]
  [aw : AddCommGroup W]
  [mv : Module (ZMod p) V]
  [mw : Module (ZMod p) W]
  J : Finset (Fin k)
  s : Split J
  eval : V →ₗ[ZMod p] W →ₗ[ZMod p] ZMod p
  read : Finset (Fin k) → L → Set (V × W)

attribute [instance] Plan.av Plan.aw Plan.mv Plan.mw

variable (P : Plan p k L)

abbrev Value := P.V × P.W
abbrev Vector := Slots k → Value P
abbrev Observation := Submodule (ZMod p) (Vector P)

def active (j : Slots k) : Prop :=
  ∃ (c : Cell P.s.cells Bool) (H : Finset (Fin k)), H ⊆ P.s.cells ∧ j = cut c H

open scoped Classical in
def support (j : Slots k) : Finset (Fin k) :=
  if active P j then j.image Prod.fst else ∅

open scoped Classical in
def values (j : Slots k) (l : L) : Set (Value P) :=
  if active P j then P.read (support P j) l else ∅

def U (t : Table k L) (j : Slots k) := span (ZMod p)
  {u | ∃ l ∈ t (support P j), u ∈ values P j l}

def β : P.V →+ P.W →+ ZMod p where
  toFun v := (P.eval v).toAddMonoidHom
  map_zero' := by ext y; simp
  map_add' := by intro x y; ext z; simp

def D : Value P →ₗ[ZMod p] Value P →ₗ[ZMod p] ZMod p where
  toFun u := {
    toFun := fun v => P.eval u.1 v.2 - P.s.exponent • P.eval v.1 u.2
    map_add' := by
      intro a b
      simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,smul_add]
      abel
    map_smul' := by
      intro t v
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,
        RingHom.id_apply,smul_sub]
      rw [smul_comm t P.s.exponent] }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,map_add,
      LinearMap.add_apply,smul_add]
    abel
  map_smul' := by
    intro t u
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Prod.smul_fst,Prod.smul_snd,map_smul,
      LinearMap.smul_apply,RingHom.id_apply,smul_sub]
    rw [smul_comm t P.s.exponent]

theorem oriented : Fresh.Oriented P.s (β P) (D P) := fun _ _ => rfl

def wins (t : Table k L) : Prop :=
  ∀ c : Cell P.s.cells Bool, ∃ j : Directions.Part P.s.cells,
    ∃ u ∈ U P t (left c j), ∃ v ∈ U P t (right c j), D P u v ≠ 0

theorem present (c : Cell P.s.cells Bool) {H : Finset (Fin k)} (h : H ⊆ P.s.cells) :
    active P (cut c H) := ⟨c,H,h,rfl⟩

theorem projected (c : Cell P.s.cells Bool) {H : Finset (Fin k)} (h : H ⊆ P.s.cells) :
    support P (cut c H) = H := by
  rw [support,ite_eq_left (present P c h)]
  ext i
  constructor
  · intro hi
    obtain ⟨⟨j,a⟩,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨u,hu,e⟩ := mem_image.mp hj
    exact (congrArg Prod.fst e) ▸ (mem_filter.mp hu).2
  · intro hi
    let u : ↥P.s.cells := ⟨i,h hi⟩
    exact mem_image.mpr ⟨(i,c u),(Directions.mem c H u _).mpr ⟨hi,rfl⟩,rfl⟩

theorem on_cut (t : Table k L) (c : Cell P.s.cells Bool)
    {H : Finset (Fin k)} (h : H ⊆ P.s.cells) :
    U P t (cut c H) = span (ZMod p) {u | ∃ l ∈ t H, u ∈ P.read H l} := by
  simp only [U,values,ite_eq_left (present P c h),projected P c h]

end MRChecks.Layout
#print axioms MRChecks.Layout.oriented
#print axioms MRChecks.Layout.on_cut
