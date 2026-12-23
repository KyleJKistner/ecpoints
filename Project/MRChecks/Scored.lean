import MRChecks.ReducedPair
import MRChecks.Patterns

/-!
# One lattice for each shift, from the stabilized face records

The score is a sum of bounded strictly increasing grades on a lattice
interval. The length in the manuscript is one such grade. The first
lemma also permits the cardinality of the image in a finite quotient.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Scored
open Submodule MRChecks.Power

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {k colors l : ℕ} {L : Type} {π : R}

structure Grade (π : R) (l : ℕ) (M : Type) [AddCommGroup M] [Module R M] where
  val : Submodule R M → ℕ
  cap : ℕ
  bound : ∀ P, val P ≤ cap
  grow : ∀ P Q, multiples π l M ≤ P → P < Q → val P < val Q

def cardinal (π : R) (l : ℕ) (M : Type) [AddCommGroup M] [Module R M]
    [Finite (M ⧸ multiples π l M)] : Grade π l M where
  val P := ((P.map (multiples π l M).mkQ) : Set (M ⧸ multiples π l M)).ncard
  cap := Nat.card (M ⧸ multiples π l M)
  bound _ := Set.ncard_le_card _
  grow P Q floor pq := by
    let T := multiples π l M
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨map_mono pq.le,?_⟩
    intro bad
    apply pq.not_ge
    intro x hx
    have z : T.mkQ x ∈ P.map T.mkQ := bad (show T.mkQ x ∈ Q.map T.mkQ from ⟨_,hx,rfl⟩)
    obtain ⟨y,hy,e⟩ := z
    have h : y - x ∈ P := floor ((Submodule.Quotient.eq (p := T)).mp e)
    simpa using P.sub_mem hy h

abbrev Table (k : ℕ) (L : Type) := Finset (Fin k) → Set L

structure Side (π : R) (l k colors : ℕ) (L M : Type) [AddCommGroup M] [Module R M] where
  grade : Grade π l M
  read : Fin colors → Finset (Fin k) → L → Set M

variable (G : Side π l k colors L M) (t : Table k L)

def values (c : Fin colors) (D : Set (Fin k)) : Set M :=
  {v | ∃ H : Finset (Fin k), ↑H ⊆ D ∧ ∃ a ∈ t H, v ∈ G.read c H a}

def lattice (c : Fin colors) (D : Set (Fin k)) :=
  span R (values G t c D) ⊔ multiples π (l+1) M

def depth := ∀ c, multiples π l M ≤ lattice G t c ∅

theorem nested (c : Fin colors) : Monotone (lattice G t c) := by
  intro A B sub
  apply sup_le_sup _ le_rfl
  apply span_mono
  rintro v ⟨H,h,a,ha,hv⟩
  exact ⟨H,h.trans sub,a,ha,hv⟩

theorem floor (h : depth G t) (c : Fin colors) (D : Set (Fin k)) :
    multiples π l M ≤ lattice G t c D := (h c).trans (nested G t c (Set.empty_subset D))

def score (D : Set (Fin k)) := ∑ c, G.grade.val (lattice G t c D)

theorem maximum (D : Set (Fin k)) : score G t D ≤ colors * G.grade.cap := by
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    (fun c _ => G.grade.bound (lattice G t c D))) ?_
  simp

theorem ordered (h : depth G t) (c : Fin colors) {A B : Set (Fin k)} (sub : A ⊆ B) :
    G.grade.val (lattice G t c A) ≤ G.grade.val (lattice G t c B) := by
  rcases (nested G t c sub).eq_or_lt with eq|lt
  · exact (congrArg G.grade.val eq).le
  · exact (G.grade.grow _ _ (floor G t h _ _) lt).le

theorem growing (h : depth G t) : Monotone (score G t) := by
  intro A B sub
  exact Finset.sum_le_sum (fun c _ => ordered G t h c sub)

theorem unchanged (h : depth G t) {A B : Set (Fin k)} (sub : A ⊆ B)
    (e : score G t A = score G t B) (c : Fin colors) :
    lattice G t c A = lattice G t c B := by
  by_contra ne
  have strict := G.grade.grow _ _ (floor G t h c A) (lt_of_le_of_ne (nested G t c sub) ne)
  exact e.not_lt (Finset.sum_lt_sum (fun j _ => ordered G t h j sub)
    ⟨c,Finset.mem_univ c,strict⟩)

theorem generates (h : depth G t) {A B : Set (Fin k)} (sub : A ⊆ B)
    (e : score G t A = score G t B) (c : Fin colors) :
    lattice G t c B = span R (values G t c A) ⊔ multiples π (l+1) M :=
  (unchanged G t h sub e c).symm

end MRChecks.Scored
#print axioms MRChecks.Scored.generates
