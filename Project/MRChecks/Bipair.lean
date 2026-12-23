import MRChecks.Grid
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Prod

/-!
# Fixed coefficient spaces at two successive orders

On the first block the first projections span. On the second block
some second projection is nonzero. No irreducibility assumption is
made on either projection over the residue field.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Bipair

open Submodule
variable {k p : ℕ} [Fact p.Prime]

/-- The spaces, including the possible relation between two projected
components in one slot, are retained for both parities. -/
structure System (p k : ℕ) [Fact p.Prime] where
  X : Type
  Y : Type
  [xAdd : AddCommGroup X]
  [yAdd : AddCommGroup Y]
  [xScalar : Module (ZMod p) X]
  [yScalar : Module (ZMod p) Y]
  pairing : X →ₗ[ZMod p] Y →ₗ[ZMod p] ZMod p
  separates : ∀ y : Y, y ≠ 0 → ∃ x, pairing x y ≠ 0
  U : Set (Fin k) → Submodule (ZMod p) (X × Y)
  remaining : Set (Fin k) → Set (Fin k) → ℕ

attribute [instance] System.xAdd System.yAdd System.xScalar System.yScalar

variable (S : System p k) (L R : Set (Fin k))

def generates : Prop :=
  span (ZMod p) {x : S.X | ∃ I ⊆ L, ∃ y, (x,y) ∈ S.U I} = ⊤ ∧
  ∃ J ⊆ R, ∃ v ∈ S.U J, v.2 ≠ 0

/-- Find a pair of slots on which dual evaluation is nonzero. -/
theorem raw (h : generates S L R) :
    ∃ I ⊆ L, ∃ J ⊆ R, ∃ u ∈ S.U I, ∃ v ∈ S.U J, S.pairing u.1 v.2 ≠ 0 := by
  obtain ⟨hspan,J,hJ,v,hv,hne⟩ := h
  obtain ⟨a,ha⟩ := S.separates _ hne
  by_contra miss
  have av : a ∈ span (ZMod p) {x : S.X | ∃ I ⊆ L, ∃ y, (x,y) ∈ S.U I} :=
    hspan.symm ▸ Submodule.mem_top
  apply ha
  refine Submodule.span_induction (p := fun x _ => S.pairing x v.2 = 0) ?_ ?_ ?_ ?_ av
  · rintro x ⟨I,hI,y,hy⟩
    by_contra hh
    exact miss ⟨I,hI,J,hJ,(x,y),hy,v,hv,hh⟩
  · simp
  · intro x y _ _ hx hy
    simp [hx,hy]
  · intro c x _ hx
    simp [hx]

def form (j : ℕ) (u v : S.X × S.Y) : ZMod p :=
  S.pairing u.1 v.2 - (-1)^j * S.pairing v.1 u.2

def detected (d : ℕ) : Prop :=
  ∃ I ⊆ L, ∃ J ⊆ R, ∃ u ∈ S.U I, ∃ v ∈ S.U J,
    form S (S.remaining I J + d) u v ≠ 0

theorem consecutive (odd : (2 : ZMod p) ≠ 0) (h : generates S L R) :
    detected S L R 0 ∨ detected S L R 1 := by
  obtain ⟨I,hI,J,hJ,u,hu,v,hv,hn⟩ := raw S L R h
  let b := (-1 : ZMod p) ^ S.remaining I J * S.pairing v.1 u.2
  rcases Grid.parity odd _ b hn with h1 | h2
  · exact Or.inl ⟨I,hI,J,hJ,u,hu,v,hv,h1⟩
  · refine Or.inr ⟨I,hI,J,hJ,u,hu,v,hv,?_⟩
    simpa only [form,pow_succ,mul_neg_one,neg_mul,sub_neg_eq_add,b] using h2

end MRChecks.Bipair
#print axioms MRChecks.Bipair.consecutive
