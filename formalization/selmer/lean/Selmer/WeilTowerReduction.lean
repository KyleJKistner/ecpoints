import Selmer.WeilTowerSpan
import Selmer.WildDual
import Selmer.TowerChoice

/-!
# The ordinary line on a ramified division tower

Reduction on coefficients is the appropriate power of the isogeny on
points. Dividing inside the formal subgroup then gives surjectivity. A
generator modulo the isogeny gives a generator at every finite level.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilTower
open Primitive Bar ContinuousFibre ConstantPositive KummerPreimage KummerControl
open SwitchRing Tower Module

section Line
variable {G R D A : Type*} [Group G] [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup A] {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
  {N : G → Filter G} {π : R} {E : Embedding J M} {W : Submodule R D}
  {B : Type*} [AddCommGroup B] {H : Subgroup G} {F : Wild.Division π N E}
  {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V] {m : ℕ}
  {f : R →+* S} {L : G →* Module.End S V}
  {k V₀ : Type*} [Field k] [AddCommGroup V₀] [Module k V₀]
  {f₀ : R →+* k} {L₀ : G →* Module.End k V₀}
  (C : Wild.Reduction F H B W)
  (X : GlobalTorsion.Sequence f (π ^ m) L J) (q : Function.Surjective f)
  (X₀ : GlobalTorsion.Sequence f₀ π L₀ J) (q₀ : Function.Surjective f₀)
  (p : V →+ V₀) (hm : 0 < m)
  (pow : ∀ x, X₀.i (p x) = π ^ (m-1) • X.i x)

include C in
theorem quotient_fixed (x : V₀) (hx : ∀ g, L₀ g x - x ∈ Wild.line X₀ q₀ W) :
    x ∈ Wild.line X₀ q₀ W := by
  apply C.fixed_full
  intro g
  rw [← X₀.equivariant,← map_sub]
  exact hx g

include C hm pow in
theorem line_image (y : V₀) :
    y ∈ Wild.line X₀ q₀ W ↔ ∃ x ∈ Wild.line X q W, p x = y := by
  constructor
  · intro hy
    obtain ⟨z,hz,e⟩ := C.formal_power X₀.divide (m-1) _ hy
    have killed : π ^ m • z = 0 := by
      rw [show π ^ m = π * π ^ (m-1) by rw [← pow_succ',Nat.sub_add_cancel hm],
        mul_smul,e,X₀.killed]
    obtain ⟨x,rfl⟩ := (X.exactness z).mp killed
    exact ⟨x,hz,X₀.injective ((pow x).trans e)⟩
  · rintro ⟨x,hx,rfl⟩
    change X₀.i (p x) ∈ W
    rw [pow]
    exact W.smul_mem _ hx

private theorem generate {x : D}
    (first : ∀ y ∈ W, π • y = 0 → ∃ r : R, r • (π ^ (m-1) • x) = y)
    (n : ℕ) (hn : n ≤ m) (y : D) (hy : y ∈ W) (kill : π ^ n • y = 0)
    (hx : x ∈ W) : ∃ a : R, a • x = y := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero,one_smul] at kill
    exact ⟨0,(zero_smul _ _).trans kill.symm⟩
  | succ n ih =>
    obtain ⟨r,hr⟩ := first _ (W.smul_mem (π ^ n) hy) (by rw [← mul_smul,← pow_succ',kill])
    let b := r * π ^ (m-1-n)
    have eq : π ^ n • (b • x) = π ^ n • y := by
      unfold b
      rw [mul_smul,smul_comm (π ^ n) r,← mul_smul (π ^ n),← pow_add,
        Nat.add_sub_of_le (show n ≤ m-1 by omega),hr]
    obtain ⟨a,ha⟩ := ih (by omega) (y - b • x) (W.sub_mem hy (W.smul_mem _ hx))
      (by rw [smul_sub,eq,sub_self])
    exact ⟨a+b,by rw [add_smul,ha,sub_add_cancel]⟩

include C hm pow in
/-- Cyclicity of the ordinary line lifts without assuming a basis over S. -/
theorem line_generator (dim : finrank k (Wild.line X₀ q₀ W) = 1) :
    ∃ x ∈ Wild.line X q W, p x ≠ 0 ∧
      ∀ y ∈ Wild.line X q W, ∃ a : S, a • x = y := by
  let U := Wild.line X₀ q₀ W
  haveI : FiniteDimensional k U := .of_finrank_eq_succ dim
  haveI : Nontrivial U := (finrank_pos_iff (R := k)).mp (by rw [show finrank k U = 1 from dim]; decide)
  obtain ⟨v,hv⟩ := exists_ne (0 : U)
  obtain ⟨x,hx,ex⟩ := (line_image C X q X₀ q₀ p hm pow v.val).mp v.property
  refine ⟨x,hx,fun h => hv (Subtype.ext (ex.symm.trans h)),?_⟩
  have first (z : D) (hz : z ∈ W) (kill : π • z = 0) :
      ∃ r : R, r • (π ^ (m-1) • X.i x) = z := by
    obtain ⟨w,rfl⟩ := (X₀.exactness z).mp kill
    obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) v hv).mp dim ⟨w,hz⟩
    obtain ⟨r,rfl⟩ := q₀ a
    exact ⟨r,by rw [← pow,ex,← X₀.scalar,show f₀ r • v.val = w from congrArg Subtype.val ha]⟩
  intro y hy
  obtain ⟨r,hr⟩ := generate first m le_rfl (X.i y) hy (X.killed y) hx
  exact ⟨f r,X.injective ((X.scalar r x).trans hr)⟩

variable [H.Normal] [Finite V₀] (mul : MulCont N) (comp : Wild.Compact N)
  (point : Wild.Point F) (dimV : finrank k V₀ = 2)
  (nonzero : ∃ y, C.σ y = 0 ∧ y ≠ 0)

include comp point dimV nonzero mul in
theorem line_dimension : finrank k (Wild.line X₀ q₀ W) = 1 := by
  let U := Wild.line X₀ q₀ W
  have proper : ¬ Function.Surjective U.subtype := by
    intro onto
    obtain ⟨b,hb,nz⟩ := nonzero
    obtain ⟨a,ha,ea⟩ := C.lift b hb
    obtain ⟨x,rfl⟩ := (X₀.exactness a).mp ha
    obtain ⟨w,rfl⟩ := onto x
    exact nz (ea.symm.trans ((C.formal _).mp w.property))
  obtain ⟨x,hx,kx⟩ := F.nonzero X₀ point
  obtain ⟨a,ha⟩ := (C.residual_test X₀ q₀ mul x).mpr (C.le_ordinary comp X₀.divide kx)
  obtain ⟨z,rfl⟩ := (FibreSubgroup.positiveBoundaries (C.positive X₀ q₀ mul)).mkQ_surjective a
  have exists_nz : ∃ g, z.val g ≠ 0 := by
    by_contra! he
    have zero : z = 0 := Subtype.ext (funext he)
    rw [zero,map_zero,map_zero] at ha
    exact hx ha.symm
  obtain ⟨g,hg⟩ := exists_nz
  exact Wild.line_in_plane U.subtype U.subtype_injective proper dimV
    ⟨z.val g,(show z.val ∈ values1 U N from z.property.2).2 g⟩
    (fun e => hg (congrArg Subtype.val e))

end Line

section Tower
variable {Γ : Type*} {J T A : Type} [Group Γ] [CommRing J]
  [AddCommGroup T] [Module J T] [AddCommGroup A] {π : J}
  {L : Γ →* Module.End J T} {N : Γ → Filter Γ} {M : Γ →* AddMonoid.End A}
  {Y : Tower π L N M} (c : Y.Compatible)
  {R k V W : Type*} [CommRing R] [Field k] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module k W] [Nontrivial W] {m : ℕ}
  {L' : Γ →* Module.End R V} {L₀ : Γ →* Module.End k W}
  (Q : Level π m L L') (Q₀ : Level π 1 L L₀)
  {D : Type} [Group D] {j : D →* Γ} {O : D → Filter D}
  (P : LocalPoints Y j O) (digits : Digits π) (hm : 0 < m)

theorem reduction_power (p : V →+ W) (square : ∀ t, p (Q.p t) = Q₀.p t) (x : V) :
    (P.residual c Q Q₀ digits hm).i (p x) =
      π ^ (m-1) • (((torsionSequence c Q).restrict j).i x) := by
  obtain ⟨t,rfl⟩ := Q.onto x
  rw [square]
  apply (P.v.embedding c).injective
  have h := Wild.identify_residual (P.data c digits) (Tower.Place.localLevel Q j)
    ((torsionSequence c Q).restrict j) (P.v.identify c Q) hm
    (Tower.Place.localLevel Q₀ j) t
  refine h.symm.trans ?_
  change P.v.i (Y.t 1 t) = P.v.i ((π ^ (m-1) • torsionMap c Q (Q.p t)).val)
  rw [torsionMap_eq,scalar_at]
  apply congrArg P.v.i
  change Y.t 1 t = Y.t m _
  simpa only [Nat.add_comm 1, Nat.sub_add_cancel hm] using (raise_index c 1 (m-1) t).symm

end Tower
end Selmer.WeilTower

#print axioms Selmer.WeilTower.quotient_fixed
#print axioms Selmer.WeilTower.line_image
#print axioms Selmer.WeilTower.line_generator
#print axioms Selmer.WeilTower.line_dimension
#print axioms Selmer.WeilTower.reduction_power
