import MRField.Release.QAInterpRecovery

/-! Transport of already integral proper coefficients.  The input at
each index is membership of its projection in the scaled sublattice.
No change to the top convention, polynomial action or point values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace QAInterp
open MRChecks.Power MRChecks.Interpolation Finset
open scoped Classical
namespace Scaled

variable {R T V P G ι : Type} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup V] [Module R V] [AddCommGroup P] [Module R P]
    {π : R} {h e : ℕ} (f : T →ₗ[R] V) (inc : P →ₗ[R] V)
    (reg : regular π V) (inj : Function.Injective inc)

include reg inj in
theorem regular_sub : regular π P := by
  intro n x y he
  exact inj (reg n (by simpa only [map_smul] using congrArg inc he))

include reg inj in
theorem cancel (x : P) (hx : π^h • inc x = 0) : x = 0 :=
  inj (reg h (by dsimp only; rw [hx,map_zero,smul_zero]))

variable (D : Finset ι) (raw : G → Finset ι → T) (z : G → Finset ι → P)

theorem choose (h : ℕ) (π : R)
    (missing : ∀ g, raw g D = 0)
    (mem : ∀ g, ∀ H ⊂ D, ∃ x : P, f (raw g H) = π^h • inc x) :
    ∃ z : G → Finset ι → P, (∀ g, z g D = 0) ∧
      (∀ g, ∀ H ⊆ D, f (raw g H) = π^h • inc (z g H)) ∧
      (∀ g H, ¬ H ⊆ D → z g H = 0) := by
  have aux (g : G) (H : Finset ι) :
      ∃ x : P, (H ⊆ D → f (raw g H) = π^h • inc x) ∧ (¬ H ⊂ D → x = 0) := by
    by_cases hh : H ⊂ D
    · obtain ⟨x,hx⟩ := mem g H hh
      exact ⟨x,fun _ => hx,fun hn => (hn hh).elim⟩
    refine ⟨0,fun le => ?_,fun _ => rfl⟩
    have eq : H = D := Classical.byContradiction (fun ne => hh (Finset.ssubset_iff_subset_ne.mpr ⟨le,ne⟩))
    rw [eq,missing,map_zero,map_zero,smul_zero]
  choose z hz high using aux
  exact ⟨z,fun g => high g D (lt_irrefl D),hz,
    fun g H hh => high g H (fun h => hh (Finset.ssubset_iff_subset_ne.mp h).1)⟩

variable (eq : ∀ g, ∀ H ⊆ D, f (raw g H) = π^h • inc (z g H))

include eq in
theorem evaluation (g : G) (H : Finset ι) (hh : H ⊆ D) :
    f (eval π (raw g) H) = π^h • inc (eval π (z g) H) := by
  simp only [eval,map_sum,map_smul,Finset.smul_sum]
  refine sum_congr rfl fun I hi => ?_
  rw [eq g I ((mem_powerset.mp hi).trans hh),smul_comm]

include eq reg inj in
theorem zero (g : G) (H : Finset ι) (hh : H ⊆ D) (van : raw g H = 0) :
    z g H = 0 := by
  apply cancel inc reg inj (h := h)
  rw [← eq g H hh,van,map_zero]

include eq reg inj in
theorem continuous [TopologicalSpace G]
    (inside : ∀ x : V, π^e • x ∈ LinearMap.range inc)
    (H : Finset ι) (hh : H ⊆ D)
    (lc : ∀ n : ℕ, IsLocallyConstant
      (fun g => (Submodule.Quotient.mk (raw g H) : Dig π n T))) (q : ℕ) :
    IsLocallyConstant (fun g => (Submodule.Quotient.mk (z g H) : Dig π q P)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (lc (h + (q+e))) g] with g' he
  apply (Submodule.Quotient.eq _).mpr
  refine scaled_digits reg f inc inj inside (Nat.le_refl (h + (q+e)))
    ((Submodule.Quotient.eq _).mp he) ?_
  rw [map_sub,map_sub,smul_sub,eq g' H hh,eq g H hh]

include eq reg inj in
theorem equation [Group G] (a : G → Module.End R T) (b : G → Module.End R V)
    (c : G → Module.End R P) (af : ∀ g x, f (a g x) = b g (f x))
    (ci : ∀ g x, inc (c g x) = b g (inc x))
    (g g' : G) (H : Finset ι) (hh : H ⊆ D) (r : R)
    (old : r • a g (eval π (raw g') H) - eval π (raw (g*g')) H +
      eval π (raw g) H = 0) :
    r • c g (eval π (z g') H) - eval π (z (g*g')) H + eval π (z g) H = 0 := by
  apply cancel inc reg inj (h := h)
  have d := congrArg f old
  rw [map_add,map_sub,map_smul,af,map_zero,evaluation f inc D raw z eq g' H hh,
    evaluation f inc D raw z eq (g*g') H hh,evaluation f inc D raw z eq g H hh,
    map_smul] at d
  rw [map_add,map_sub,map_smul,ci,smul_add,smul_sub,smul_comm (π^h) r]
  exact d

end Scaled
end QAInterp
#print axioms QAInterp.Scaled.regular_sub
#print axioms QAInterp.Scaled.choose
#print axioms QAInterp.Scaled.evaluation
#print axioms QAInterp.Scaled.zero
#print axioms QAInterp.Scaled.continuous
#print axioms QAInterp.Scaled.equation
