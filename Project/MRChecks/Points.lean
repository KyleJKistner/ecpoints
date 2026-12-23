import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Module.NatInt

/-!
# Fixed exceptional fields in the equal-rank case

Use the group of all geometric points, its fixed subgroup, and the
subgroups over the extensions being counted. Northcott enters as
finiteness of torsion contained in their union. Finiteness of every
multiplication fiber and finiteness of the base group modulo n are
also inputs. There is no bounded-index hypothesis on the extension
subgroups in advance.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Points

variable {P I : Type} [AddCommGroup P]

def torsion (x : P) := ∃ n : ℕ, 0 < n ∧ n • x = 0

theorem annihilator (s : Set P) (hs : s.Finite) (finite : ∀ x ∈ s, torsion x) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, n • x = 0 := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1,Nat.one_pos,by simp⟩
  | @insert a s hne hs ih =>
    obtain ⟨m,hm,ha⟩ := finite a (Set.mem_insert _ _)
    obtain ⟨n,hn,h⟩ := ih fun x hx => finite x (Set.mem_insert_of_mem _ hx)
    refine ⟨n*m,Nat.mul_pos hn hm,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxs
    · rw [mul_smul,ha,smul_zero]
    · rw [Nat.mul_comm,mul_smul,h x hxs,smul_zero]

structure Family (P I : Type) [AddCommGroup P] where
  base : AddSubgroup P
  points : I → AddSubgroup P
  inc : ∀ i, base ≤ points i
  G : Type
  action : G → P →+ P
  stable : ∀ g i x, x ∈ points i → action g x ∈ points i
  fixed : ∀ x, x ∈ base ↔ ∀ g, action g x = x
  bounded : Set.Finite {x | (∃ i, x ∈ points i) ∧ torsion x}
  reps : ∀ n : ℕ, 0 < n → ∃ r : Set P, r.Finite ∧
    ∀ x ∈ base, ∃ y ∈ base, x - n • y ∈ r
  division : ∀ n : ℕ, 0 < n → ∀ x : P, Set.Finite {y | n • y = x}

variable (D : Family P I)

def newRank : Set I :=
  {i | ∃ x ∈ D.points i, ∀ n : ℕ, 0 < n → n • x ∉ D.base}

def equal : Set I := {i | D.points i = D.base}

theorem uniform_multiple :
    ∃ n : ℕ, 0 < n ∧ ∀ i ∉ newRank D, ∀ x ∈ D.points i, n • x ∈ D.base := by
  obtain ⟨n,hn,kill⟩ := annihilator _ D.bounded (fun _ h => h.2)
  refine ⟨n,hn,?_⟩
  intro i hi x hx
  have ex : ∃ m : ℕ, 0 < m ∧ m • x ∈ D.base := by
    by_contra! bad
    exact hi ⟨x,hx,bad⟩
  obtain ⟨m,hm,hb⟩ := ex
  apply (D.fixed _).mpr
  intro g
  rw [map_nsmul]
  apply sub_eq_zero.mp
  rw [← smul_sub]
  exact kill _ ⟨⟨i,(D.points i).sub_mem (D.stable g i x hx) hx⟩,
    m,hm,by rw [smul_sub,← map_nsmul,(D.fixed _).mp hb g,sub_self]⟩

theorem representatives (n : ℕ) (hn : 0 < n) :
    ∃ s : Set P, s.Finite ∧ ∀ x : P, n • x ∈ D.base →
      ∃ y ∈ D.base, x - y ∈ s := by
  obtain ⟨r,hr,reduce⟩ := D.reps n hn
  refine ⟨⋃ u ∈ r, {x | n • x = u}, hr.biUnion (fun u _ => D.division n hn u),?_⟩
  intro x hx
  obtain ⟨y,hy,hit⟩ := reduce _ hx
  exact ⟨y,hy,Set.mem_biUnion hit (show n • (x-y) = _ from smul_sub n x y)⟩

/-- A fixed finite list of nonrational points covers every failure of
point-group equality in the absence of rank growth. -/
theorem finite_list :
    ∃ s : Finset P, (∀ x ∈ s, x ∉ D.base) ∧
      ∀ i ∉ newRank D, i ∉ equal D → ∃ x ∈ s, x ∈ D.points i := by
  classical
  obtain ⟨n,hn,mult⟩ := uniform_multiple D
  obtain ⟨s,hs,h⟩ := representatives D n hn
  refine ⟨hs.toFinset.filter (fun x => x ∉ D.base),
    fun x hx => (Finset.mem_filter.mp hx).2,?_⟩
  intro i no ne
  have ex : ∃ x ∈ D.points i, x ∉ D.base := by
    by_contra! bad
    exact ne (le_antisymm (show D.points i ≤ D.base from fun x => bad x) (D.inc i))
  obtain ⟨x,hx,out⟩ := ex
  obtain ⟨y,hy,mem⟩ := h x (mult i no x hx)
  refine ⟨x-y,Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr mem,?_⟩,
    (D.points i).sub_mem hx (D.inc i hy)⟩
  intro hin
  exact out (by simpa using D.base.add_mem hin hy)

end MRChecks.Points
#print axioms MRChecks.Points.finite_list
