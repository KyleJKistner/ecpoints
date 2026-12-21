import Selmer.KummerControl

/-!
# Degreewise injectivity of a minimal Kummer presentation

The only extra integral requirements are injectivity of the relation
matrix and divisibility of each of its columns by π. This proves
independence on cochains after any reduction, including the residue
field test used to split the positive terms in the common model.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerControl
open Filter Bar FibreSubgroup ContinuousFibre

variable {R T G X Y : Type*} [CommRing R] [AddCommGroup T] [Module R T] [Group G]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {π : R} {L : G →* Module.End R T} {N : G → Filter G}
  {P : Submodule R (H π L N)} {A : Lattice π L N} {D : Presentation P X Y}
  {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
  {L' : G →* Module.End S V} {m : ℕ} {ι : Type*}

section Independence

theorem independent_of_kernel (ρ : R →+* S) (onto : Function.Surjective ρ)
    (killed : ρ (π ^ m) = 0) (q : X →+ V)
    (smul : ∀ r x, q (r • x) = ρ r • q x)
    (ker : ∀ x, q x = 0 → ∃ y, x = π ^ m • y) (e : Basis ι R X) :
    LinearIndependent S (fun i => q (e i)) := by
  classical
  rw [linearIndependent_iff']
  intro s a h i hi
  choose r hr using fun j => onto (a j)
  have hz : q (∑ j ∈ s, r j • e j) = 0 := by
    rw [map_sum]
    simpa only [smul,hr] using h
  obtain ⟨y,hy⟩ := ker _ hz
  have eq : r i = π ^ m * e.coord i y := by
    have t := congrArg (e.coord i) hy
    rw [map_sum,Finset.sum_eq_single_of_mem i hi] at t
    · simpa [Basis.coord_apply] using t
    · intro j _ hji
      simp [Basis.coord_apply,Finsupp.single_eq_of_ne hji,hji.symm]
  rw [← hr,eq,map_mul,killed,zero_mul]

end Independence

namespace Presentation

/-- For the diagonal presentation this follows from positive exponents
on the torsion summands and regularity of the uniformizer. -/
structure Minimal (D : Presentation P X Y) : Prop where
  injective : Function.Injective D.d
  divisible : ∀ x, ∃ y, D.d x = π • y

namespace Lift
variable (U : D.Lift A) (min : D.Minimal) (Q : Level π m L L')

include min in
theorem reflect_zero (m : ℕ) (x : X) (w : T) (h : U.a x = π ^ m • w) :
    ∃ s, x = π ^ m • s := by
  induction m generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    rw [pow_succ',mul_smul] at h
    obtain ⟨y,hy⟩ := min.divisible x
    have eq : U.b y = A.delta (π ^ n • w) := by
      have e := U.chain x
      rw [h,hy,map_smul A.delta,map_smul U.b] at e
      exact Subtype.ext (funext fun g => A.regular (congrArg
        (fun c : Z π L N => c.val g) e.symm))
    have hz : D.gen y = 0 := by
      apply Subtype.ext
      rw [← U.represents,eq,A.principal_zero]
      rfl
    obtain ⟨s,hs⟩ := D.relations _ hz
    have hx : x = π • s := min.injective (by rw [hy,map_smul,hs])
    rw [hx,map_smul] at h
    obtain ⟨u,hu⟩ := ih s (A.regular h)
    exact ⟨u,by rw [hx,hu,pow_succ',mul_smul]⟩

include min in
theorem reflect_one (m : ℕ) (y : Y) (h : ∀ g, ∃ t, (U.b y).val g = π ^ m • t) :
    ∃ v, y = π ^ m • v := by
  obtain ⟨s,v,w,hv,hw⟩ := U.congruence m y 0 (by
    intro g
    simpa [d0] using h g)
  rw [sub_zero] at hw
  obtain ⟨u,rfl⟩ := U.reflect_zero min m s w hw
  rw [map_smul] at hv
  exact ⟨v + D.d u, by rw [smul_add,← hv,sub_add_cancel]⟩

include min in
theorem independent_zero (killed : Q.ρ (π ^ m) = 0) (e : Basis ι R X) :
    LinearIndependent S (fun i => Q.p (U.a (e i))) := by
  apply independent_of_kernel Q.ρ Q.surj killed (Q.p.comp U.a.toAddMonoidHom) _ _ e
  · intro r x
    change Q.p (U.a (r • x)) = _
    rw [map_smul,Q.smul]
    rfl
  · intro x hx
    obtain ⟨w,hw⟩ := (Q.kernel _).mp hx
    exact U.reflect_zero min m x w hw

include min in
theorem independent_one (killed : Q.ρ (π ^ m) = 0) (e : Basis ι R Y) :
    LinearIndependent S (fun i g => Q.p ((U.b (e i)).val g)) := by
  let q := (Q.p.compLeft G).comp ((Z π L N).subtype ∘ₗ U.b).toAddMonoidHom
  apply independent_of_kernel Q.ρ Q.surj killed q _ _ e
  · intro r x
    funext g
    change Q.p ((U.b (r • x)).val g) = _
    rw [map_smul]
    exact Q.smul r ((U.b x).val g)
  · intro x hx
    exact U.reflect_one min m x fun g => (Q.kernel _).mp (congrFun hx g)

end Lift
end Presentation
end Selmer.KummerControl

#print axioms Selmer.KummerControl.Presentation.Lift.reflect_zero
#print axioms Selmer.KummerControl.Presentation.Lift.reflect_one
#print axioms Selmer.KummerControl.Presentation.Lift.independent_zero
#print axioms Selmer.KummerControl.Presentation.Lift.independent_one
