import Selmer.WeilTowerSpan
import Selmer.MixedModelProjective
import Selmer.ProjectiveTablesRing

/-!
# A mixed ordinary chart from a constant line

A generator with nonzero residue has a unit coordinate in any basis.
Consequently its constant extension is free of rank one. Only the
diagonal pairing on the original line has to be tested.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilTower
open Primitive Bar ContinuousFibre ConstantPositive

variable {R B k V W Y : Type*} [CommRing R] [CommRing B] [Field k]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module B W]
  [AddCommGroup Y] [Module k Y]
  (i : V →+ W) (U : Submodule R V) (ι : R →+* B)
  (smul : ∀ a x, i (a • x) = ι a • i x)
  {p : W →+ Y}

include smul in
theorem extend_cyclic {x : V} (generate : ∀ y ∈ U, ∃ a : R, a • x = y)
    (w : W) (hw : w ∈ extend B i U) : ∃ r : B, r • i x = w := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y,rfl⟩ := hy
    obtain ⟨a,ha⟩ := generate y.val y.property
    exact ⟨ι a,(smul a x).symm.trans (congrArg i ha)⟩
  | zero => exact ⟨0,zero_smul _ _⟩
  | add y z _ _ hy hz =>
    obtain ⟨r,rfl⟩ := hy
    obtain ⟨s,rfl⟩ := hz
    exact ⟨r+s,add_smul _ _ _⟩
  | smul t y _ hy =>
    obtain ⟨r,rfl⟩ := hy
    exact ⟨t*r,mul_smul _ _ _⟩

variable [StarRing B] [StarRing k] {G : Type*} [Group G]
  {L : G →* Module.End R V} {H : G →* Module.End B W} {L₀ : G →* Module.End k Y}
  {N : G → Filter G} {f : Translation.Form B W} {f₀ : Translation.Form k Y}
  {χ : G →* B} {χ₀ : G →* k} (T : Chart.Transition p f χ f₀ χ₀ H L₀)
  (units : ∀ r, T.ρ r ≠ 0 → IsUnit r)
  (gen : ∃ x ∈ U, p (i x) ≠ 0 ∧ ∀ y ∈ U, ∃ a : R, a • x = y)

include units in
theorem scalar_injective [Module.Free B W] (w : W) (hw : p w ≠ 0) :
    Function.Injective (fun a : B => a • w) := by
  let b := Module.Free.chooseBasis B W
  have exists_unit : ∃ j, IsUnit (b.repr w j) := by
    by_contra! h
    apply hw
    rw [← b.linearCombination_repr w,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
    exact Finset.sum_eq_zero (fun j _ => by
      rw [T.smul,not_ne_iff.mp (mt (units _) (h j)),zero_smul])
  obtain ⟨j,hj⟩ := exists_unit
  intro r s e
  have h := congrArg (fun x => b.repr x j) e
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul] at h
  exact hj.mul_right_cancel h

include smul units gen in
theorem extend_free [Module.Free B W] : Module.Free B (extend B i U) := by
  obtain ⟨x,hx,nz,g⟩ := gen
  let φ : B →ₗ[B] extend B i U :=
    { toFun := fun a => ⟨a • i x,Submodule.smul_mem _ _ (mem_extend i U _ hx)⟩
      map_add' := fun r s => Subtype.ext (add_smul r s (i x))
      map_smul' := fun r s => Subtype.ext (mul_smul r s (i x)) }
  have inj : Function.Injective φ :=
    fun _ _ h => scalar_injective T units _ nz (congrArg Subtype.val h)
  have surj : Function.Surjective φ := by
    intro y
    obtain ⟨a,ha⟩ := extend_cyclic i U ι smul g y.val y.property
    exact ⟨a,Subtype.ext ha⟩
  exact Module.Free.of_equiv (LinearEquiv.ofBijective φ ⟨inj,surj⟩)

omit [Group G] [StarRing k] in
include smul gen in
theorem extend_isotropic (diag : ∀ x ∈ U, f.pair (i x) (i x) = 0) :
    ∀ x ∈ extend B i U, ∀ y ∈ extend B i U, f.pair x y = 0 := by
  obtain ⟨x,hx,_,g⟩ := gen
  intro y hy z hz
  obtain ⟨r,rfl⟩ := extend_cyclic i U ι smul g y hy
  obtain ⟨s,rfl⟩ := extend_cyclic i U ι smul g z hz
  rw [f.smul,f.smul_right,diag x hx,mul_zero,mul_zero]

variable (U₀ : Submodule k Y)
  (image : ∀ y, y ∈ U₀ ↔ ∃ x ∈ U, p (i x) = y)

include image in
theorem extend_image : T.image (extend B i U) = U₀ := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x,rfl⟩ := hy
      exact (image _).mpr ⟨x.val,x.property,rfl⟩
    | zero => rw [map_zero]; exact U₀.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact U₀.add_mem hy hz
    | smul a y _ hy => rw [T.smul]; exact U₀.smul_mem _ hy
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (image y).mp hy
    exact T.red _ _ (mem_extend i U _ hx)

variable [Finite B] [Finite W] [Module.Free B W]

set_option maxHeartbeats 1200000 in
def ordinary_chart
    (ker : ∀ x, p x = 0 → x ∈ RingHom.ker T.ρ • (⊤ : Submodule B W))
    (mul : MulCont N) (a : LC₁ N L) (b : LC₁ N H) (a₀ : LC₁ N L₀)
    (act : ∀ g x, i (L g x) = H g (i x))
    (s : ∀ g x, x ∈ U → L g x ∈ U) (s₀ : ∀ g x, x ∈ U₀ → L₀ g x ∈ U₀)
    (diag : ∀ x ∈ U, f.pair (i x) (i x) = 0)
    (h₀ : ∀ x, (∀ g, L₀ g x - x ∈ U₀) → x ∈ U₀)
    (h₂ : ∀ z, LC₂ N z → (∀ g h, z g h ∈ U₀) → d2 L₀ z = 0 →
      ∃ y, LC₁ N y ∧ (∀ g, y g ∈ U₀) ∧ d1 L₀ y = z) :
    Chart p (RingHom.ker T.ρ) f χ f₀ χ₀
      (ConstantPositive.positive i (Positive.ordinary mul a U s) (Or.inl act))
      (Positive.ordinary mul a₀ U₀ s₀) := by
  let P := extend B i U
  letI : Module.Free B P := extend_free i U ι smul T units gen
  letI : Module.Finite B P := Module.Finite.of_finite
  have eq : T.image P = U₀ := extend_image i U T U₀ image
  have eq₀ : Positive.ordinary mul a₀ U₀ s₀ =
      T.ordinary mul b P (extend_stable i U act s) := by
    unfold Chart.Transition.ordinary
    subst U₀
    rfl
  rw [extend_ordinary i U act s mul a b,eq₀]
  exact MixedModel.ordinary T (ProjectiveTables.JetRing.ker_nilpotent units) ker
    mul b P (extend_stable i U act s) (extend_isotropic i U ι smul gen diag)
    (by rw [eq]; exact h₀) (by rw [eq]; exact h₂)

end Selmer.WeilTower

#print axioms Selmer.WeilTower.extend_free
#print axioms Selmer.WeilTower.extend_isotropic
#print axioms Selmer.WeilTower.extend_image
#print axioms Selmer.WeilTower.ordinary_chart
