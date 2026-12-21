import Selmer.WildResidual
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The ordinary local condition for a possibly wild twist

At a prime residue field, one rational point not divisible by the
geometric isogeny suffices if the residual positive H¹ is a line.
This avoids comparing two infinite coranks. All finite-level preimages
are then obtained from the same group of geometric primitives.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Wild
open Filter Primitive Bar ContinuousFibre FibreSubgroup Module

variable {G R D A : Type*} [Group G] [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup A] {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
  {N : G → Filter G} {π : R} {E : Embedding J M} {W : Submodule R D}
  {B : Type*} [AddCommGroup B] {H : Subgroup G} {F : Division π N E}
  {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V] {m : ℕ}
  {f : R →+* S} {L : G →* Module.End S V}

/-- A single rational point outside the image of the isogeny on rational points. -/
def Point (F : Division π N E) : Prop :=
  ∃ a, (∀ g, M g a = a) ∧ ¬ ∃ z, (∀ g, M g z = z) ∧ F.φ z = a

theorem Division.nonzero (F : Division π N E) (X : GlobalTorsion.Sequence f π L J)
    (point : Point F) : ∃ x : H1 L N, x ≠ 0 ∧ X.mapH N x ∈ kummer E N := by
  obtain ⟨a,ha,h⟩ := point
  obtain ⟨c,b,hb,hc⟩ := F.residual_cycle X a ha
  refine ⟨(boundaries L N).mkQ c,?_,(mem_kummer (X.mapZ N c)).mpr ⟨b,hc⟩⟩
  intro e
  have zero : delta M 0 = E.i ∘ (X.mapZ N 0).val := by
    funext g
    simp [delta]
  obtain ⟨u,hu,eu⟩ := F.residual_difference X c 0 b 0 hc zero (e.trans (map_zero _).symm)
  rw [map_zero,sub_zero,hb] at eu
  exact h ⟨u,hu,eu⟩

namespace Reduction
variable {k V₀ : Type*} [Field k] [AddCommGroup V₀] [Module k V₀] [Finite V₀]
  {f₀ : R →+* k} {L₀ : G →* Module.End k V₀}
  (C : Reduction F H B W) (X₀ : GlobalTorsion.Sequence f₀ π L₀ J)
  (q₀ : Function.Surjective f₀) (mul : MulCont N) (comp : Compact N)
  (prime : Function.Surjective (Int.cast : ℤ → k)) (point : Point F)
  (dim : finrank k (PositiveH1 (C.positive X₀ q₀ mul)) = 1)

include comp prime point dim in
/-- Prime-field residual criterion. The nonzero finite Kummer class
generates the positive image. Its infinite image can be zero. -/
theorem of_point [H.Normal] : kummer E N = (ordinaryImage J N W).toAddSubgroup := by
  obtain ⟨x,hx,kx⟩ := F.nonzero X₀ point
  obtain ⟨v,hv⟩ := (C.residual_test X₀ q₀ mul x).mpr (C.le_ordinary comp X₀.divide kx)
  have nz : v ≠ 0 := by
    intro h
    rw [h,map_zero] at hv
    exact hx hv.symm
  apply C.of_residual X₀ q₀ mul comp
  rintro _ ⟨w,rfl⟩
  obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) v nz).mp dim w
  obtain ⟨n,rfl⟩ := prime a
  rw [Int.cast_smul_eq_zsmul,map_zsmul,hv,map_zsmul]
  exact (kummer E N).zsmul_mem kx n

include comp prime point dim in
/-- The infinite positive submodule is exactly the geometric Kummer
condition, without assuming that geometric principality is R-linear. -/
theorem geometric [H.Normal] (b : cycles J N) :
    (boundaries J N).mkQ b ∈ ordinaryImage J N W ↔ Principal M (E.i ∘ b.val) := by
  change _ ∈ (ordinaryImage J N W).toAddSubgroup ↔ _
  rw [← C.of_point X₀ q₀ mul comp prime point dim,mem_kummer]

variable [Finite V] (X : GlobalTorsion.Sequence f (π ^ m) L J)
  (q : Function.Surjective f) (Pinf : Submodule R (H1 J N))
  (test : ∀ b : cycles J N, (boundaries J N).mkQ b ∈ Pinf ↔ Principal M (E.i ∘ b.val))

include comp prime point dim test in
/-- The input to the existing switch comparison for an independently
specified geometric local condition at any level. -/
theorem ordinary [H.Normal] : Ordinary X (C.positive X q mul) Pinf := by
  have eq : Pinf = ordinaryImage J N W := by
    ext x
    obtain ⟨b,rfl⟩ := (boundaries J N).mkQ_surjective x
    rw [test,C.geometric X₀ q₀ mul comp prime point dim]
  rw [eq]
  exact C.control X q mul X₀.divide ⟨m,rfl⟩

include comp prime point dim in
/-- Direct finite statement. The right side tests a geometric primitive
in A itself. The left side uses the actual positive cochain complex. -/
theorem finite_iff [H.Normal] (b : cycles L N) :
    (boundaries L N).mkQ b ∈ LinearMap.range (positiveMap (C.positive X q mul)) ↔
      Principal M (E.i ∘ X.i ∘ b.val) := by
  rw [(Ordinary.comparisons _ _ _ (C.control X q mul X₀.divide ⟨m,rfl⟩)).2,
    X.mapH_mk,C.geometric X₀ q₀ mul comp prime point dim]
  rfl

end Reduction
end Selmer.KummerPreimage.Wild

#print axioms Selmer.KummerPreimage.Wild.Division.nonzero
#print axioms Selmer.KummerPreimage.Wild.Reduction.of_point
#print axioms Selmer.KummerPreimage.Wild.Reduction.geometric
#print axioms Selmer.KummerPreimage.Wild.Reduction.ordinary
#print axioms Selmer.KummerPreimage.Wild.Reduction.finite_iff
