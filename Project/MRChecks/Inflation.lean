import MRChecks.ScalarRows

/-!
# Producing independent lists on the two sides of localization

For the primal side use inverse images on all proper stable subspaces.
For the dual side it suffices that an everywhere zero restriction
inflates. No proper subspace estimates on the dual side are used.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Inflation
open MRChecks.ScalarRows Module LinearMap

variable {p : ℕ} [Fact p.Prime] {Γ B : Type} [Group Γ] [Group B] {φ : Γ →* B}
    (S : Space p φ) (d : ℕ) (M : ℝ) (lower : Set ℝ)

structure Project (U : Submodule (ZMod p) S.H) where
  Small : Type
  Quot : Type
  Base : Type
  [smallAdd : AddCommGroup Small]
  [quotAdd : AddCommGroup Quot]
  [baseAdd : AddCommGroup Base]
  [smallMod : Module (ZMod p) Small]
  [quotMod : Module (ZMod p) Quot]
  [baseMod : Module (ZMod p) Base]
  [smallFin : FiniteDimensional (ZMod p) Small]
  [baseFin : FiniteDimensional (ZMod p) Base]
  project : S.E →ₗ[ZMod p] Quot
  smaller : Small →ₗ[ZMod p] S.E
  inflate : Base →ₗ[ZMod p] Quot
  exact' : ker project ≤ range smaller
  van : ∀ e, (∀ g ∈ φ.ker, S.x g e ∈ U) → project e ∈ range inflate
  earlier : (finrank (ZMod p) Small : ℝ) ∈ lower
  room : (d : ℝ) + finrank (ZMod p) Base ≤ M

attribute [instance] Project.smallAdd Project.quotAdd Project.baseAdd
  Project.smallMod Project.quotMod Project.baseMod Project.smallFin Project.baseFin

def available := ∀ U, stable S U → U ≠ ⊤ → Nonempty (Project S d M lower U)

theorem primal (large : ∀ r ∈ lower, M + r ≤ finrank (ZMod p) S.E)
    (h : available S d M lower) {χ : Functional S} (ne : χ ≠ 0) :
    ∃ e : Fin d → S.E, independent (rows S χ e) φ := by
  obtain ⟨a⟩ := h _ (invariant S χ) (proper S ne)
  have hi := Residual.restriction_rank (restricted S χ) a.project a.smaller a.inflate
    a.exact' (fun x hx => a.van x (fun _ hg => factors S χ hx hg))
  have hn : d + finrank (ZMod p) a.Base + finrank (ZMod p) a.Small ≤ finrank (ZMod p) S.E := by
    have h := (add_le_add_left a.room (finrank (ZMod p) a.Small : ℝ)).trans
      (large _ a.earlier)
    exact_mod_cast h
  apply ScalarRows.select
  omega

structure Dual where
  K : Type
  [fin : Fintype K]
  [ne : Nonempty K]
  test : K → Functional S
  separates : ∀ u, (∀ k, test k u = 0) → u = 0
  Base : Type
  [baseAdd : AddCommGroup Base]
  [baseMod : Module (ZMod p) Base]
  [baseFin : FiniteDimensional (ZMod p) Base]
  inflate : Base →ₗ[ZMod p] S.E
  van : ∀ e, (∀ g ∈ φ.ker, S.x g e = 0) → e ∈ range inflate
  room : Fintype.card K * (d : ℝ) + finrank (ZMod p) Base ≤ M

attribute [instance] Dual.fin Dual.ne Dual.baseAdd Dual.baseMod Dual.baseFin

variable (A : Dual S d M)

def allRows : S.E →ₗ[ZMod p] (∀ i, range (restricted S (A.test i))) :=
  LinearMap.pi fun i => (restricted S (A.test i)).rangeRestrict

theorem dual_bound : finrank (ZMod p) S.E ≤
    (∑ i, finrank (ZMod p) (range (restricted S (A.test i)))) + finrank (ZMod p) A.Base := by
  have sub : ker (allRows S d M A) ≤ range A.inflate := by
    intro e he
    apply A.van
    intro g hg
    apply A.separates
    intro k
    have h : (restricted S (A.test k)) e = 0 := by
      exact congrArg Subtype.val (congrFun (mem_ker.mp he) k)
    exact congrFun h ⟨g,hg⟩
  have bound := (Submodule.finrank_mono sub).trans A.inflate.finrank_range_le
  have im := (range (allRows S d M A)).finrank_le
  rw [finrank_pi_fintype] at im
  rw [← (allRows S d M A).finrank_range_add_finrank_ker]
  exact Nat.add_le_add im bound

theorem dual (large : M ≤ (finrank (ZMod p) S.E : ℝ)) :
    ∃ k : A.K, ∃ e : Fin d → S.E, independent (rows S (A.test k) e) φ := by
  have hi : Fintype.card A.K * d + finrank (ZMod p) A.Base ≤ finrank (ZMod p) S.E := by
    exact_mod_cast A.room.trans large
  have need := Nat.le_of_add_le_add_right (hi.trans (dual_bound S d M A))
  suffices ∃ k : A.K, d ≤ finrank (ZMod p) (range (restricted S (A.test k))) by
    obtain ⟨k,h⟩ := this
    exact ⟨k,ScalarRows.select S _ h⟩
  by_contra! bad
  have small := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun k _ => bad k)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at small
  exact (not_lt.mpr need) small

end MRChecks.Inflation
#print axioms MRChecks.Inflation.primal
#print axioms MRChecks.Inflation.dual
