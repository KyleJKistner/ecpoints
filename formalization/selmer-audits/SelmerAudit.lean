import Mathlib.LinearAlgebra.Dual.Lemmas
import Selmer.ArithDualEuler

/-!
# A smaller compact-cup test on the actual Selmer complexes

Adds the two reverse inclusions in ArithDualEulerRow.lean and an exact
description of the remaining radical. In the special case ker res² = 0,
large enough local image in degree one and the local adjoint alone imply
the injectivity of compactCup required in FramePresentations.lean.

These results use the original quotients. No assumption of arithmetic
Poitou–Tate duality or of nondegeneracy of the compact pairing is made.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
noncomputable section
namespace Selmer.ArithDual.Audit
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ContinuousTail ResidualSplitting ScalarRealization.Compact Subcomplex Module
open ContinuousTail.Extension

variable {k W Γ S : Type*} [Field k] [AddCommGroup W] [Module k W] [Group Γ]
  {N : Γ → Filter Γ} {A : Sites Γ S} {L : Γ →* Module.End k W}
  {O : ∀ v, A.D v → Filter (A.D v)} (G : Diagram A L N O)

/-- The local cochain in a compact cycle trivializes its global restriction. -/
theorem exact_restriction :
    LinearMap.range (projection G) = LinearMap.ker (restrictionH2 G) := by
  refine le_antisymm ?_ (projection_lift G)
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, rfl⟩ := cls_surjective (compactD G 0) (compactD G 1) x
  rw [LinearMap.mem_ker]
  funext v
  let w : LinearMap.ker (localD G v 2) :=
    ⟨Extension.res G v 2 z.val.1, by
      rw [LinearMap.mem_ker, ← res_comm]
      have hz : globalD G 2 z.val.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp z.property)
      rw [hz, map_zero]⟩
  change cls (localD G v 1) (localD G v 2) w = 0
  apply (cls_zero _ _ _).mpr
  refine ⟨z.val.2 v, ?_⟩
  exact (sub_eq_zero.mp (congrFun (congrArg Prod.snd
    (LinearMap.mem_ker.mp z.property)) v)).symm

/-- Subtract a compact boundary to kill the entire global cochain. -/
theorem exact_projection :
    LinearMap.ker (projection G) = LinearMap.range (connecting G) := by
  refine le_antisymm ?_ (projection_connecting G)
  intro x hx
  obtain ⟨z, rfl⟩ := cls_surjective (compactD G 0) (compactD G 1) x
  obtain ⟨a, ha⟩ := (cls_zero _ _ (toGlobal G z)).mp (LinearMap.mem_ker.mp hx)
  change globalD G 1 a = z.val.1 at ha
  let b : CompactZ2 G := ⟨compactD G 0 (a,0), by
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (compactD_comp G 0) (a,0)⟩
  have hb : compactClass G b = 0 := (cls_zero _ _ _).mpr ⟨(a,0), rfl⟩
  let u := z - b
  have h₀ : u.val.1 = 0 := by
    change z.val.1 - globalD G 1 a = 0
    rw [ha, sub_self]
  have he : gl G u.val = 0 := by
    unfold gl
    rw [h₀]
    rfl
  let t : localCycles A L O := ⟨loc G u.val, loc_lc G u.val, by
    funext v
    have hv := ((closed_iff G _).mp u.property).2 v
    rw [he] at hv
    exact hv⟩
  have ht : liftLocal G t = u := by
    apply Subtype.ext
    apply Prod.ext
    · exact h₀.symm
    · funext v
      apply Subtype.ext
      funext i
      rcases i with ⟨_,⟨⟩⟩
      rfl
  refine ⟨localClass A L O t, ?_⟩
  rw [connecting_apply, ht]
  change compactClass G (z - b) = compactClass G z
  exact (map_sub (compactClass G) z b).trans (by rw [hb, sub_zero])

/-- Global degree-one classes on local cohomology. Working with cocycles
as the domain avoids needing to choose representatives of global classes. -/
def localized : placeCycles L N →ₗ[k] LocalH1 A L O where
  toFun x := localClass A L O (restricted G x)
  map_add' x y := by rw [← map_add]; rfl
  map_smul' a x := by rw [← map_smul]; rfl

theorem exact_connecting :
    LinearMap.range (localized G) = LinearMap.ker (connecting G) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change connecting G (localClass A L O (restricted G x)) = 0
    rw [connecting_apply]
    apply (class_zero G _).mpr
    refine ⟨x.val, x.property.1, x.property.2, 0, ?_⟩
    change ResidualRows.res A x.val - bd A L 0 = ResidualRows.res A x.val
    funext v g
    simp [bd, d0]
  · intro x hx
    obtain ⟨a, rfl⟩ := (localBoundaries A L O).mkQ_surjective x
    obtain ⟨g,hg,dg,w,hw⟩ := (class_zero G (liftLocal G a)).mp (LinearMap.mem_ker.mp hx)
    let z : placeCycles L N := ⟨g,hg,dg⟩
    refine ⟨z, (localClass_eq A L O (restricted G z) a).mpr ⟨w,?_⟩⟩
    change ResidualRows.res A g - a.val = bd A L w
    change ResidualRows.res A g - bd A L w = a.val at hw
    rw [← hw, sub_sub_cancel]


section Linear
variable {X : Type*} [AddCommGroup X] [Module k X] [FiniteDimensional k X]

/-- No symmetry or even characteristic assumption is needed. -/
theorem self_annihilating (p : X →ₗ[k] X →ₗ[k] k) (hp : Function.Injective p)
    (P : Submodule k X) (iso : ∀ x ∈ P, ∀ y ∈ P, p x y = 0)
    (half : finrank k X ≤ 2 * finrank k P) :
    P = P.dualAnnihilator.comap p := by
  let Q := P.dualAnnihilator.comap p
  have lo : P ≤ Q :=
    fun x hx => (P.mem_dualAnnihilator (p x)).mpr (iso x hx)
  let f : Q →ₗ[k] P.dualAnnihilator :=
    (p.domRestrict Q).codRestrict P.dualAnnihilator (fun x => x.property)
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (hp (congrArg Subtype.val e))
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  exact Submodule.eq_of_le_of_finrank_le lo (show finrank k Q ≤ finrank k P by omega)
end Linear

variable [StarRing k] [TrivialStar k] {f : Translation.Form k W} {χ : Γ →* k}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  {tr : A.Top k →ₗ[k] k} (kill : Descends A χ tr N O)

/-- Compact pairing on connecting classes computes the annihilator of
the image of localization. This direction does not require trace detection. -/
theorem connecting_annihilates (x : LocalH1 A L O)
    (h : compactCup G sim (connecting G x) = 0) :
    localAdjoint G.action kill sim x ∈ (LinearMap.range (localized G)).dualAnnihilator := by
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨y,rfl⟩
  obtain ⟨a,rfl⟩ := (localBoundaries A L O).mkQ_surjective x
  change localAdjoint G.action kill sim (localClass A L O a) (localClass A L O (restricted G y)) = 0
  rw [connecting_cup]
  apply zero_on_B kill
  apply (cycleCup_zero G sim (liftLocal G a) y).mp
  change compactCup G sim (connecting G ((localBoundaries A L O).mkQ a))
    ((placeBoundaries L N).mkQ y) = 0
  rw [h]
  rfl

variable [FiniteDimensional k (LocalH1 A L O)]
  (tate : Function.Injective (localAdjoint G.action kill sim))
  (half : finrank k (LocalH1 A L O) ≤ 2 * finrank k (LinearMap.range (localized G)))

include tate half in
theorem radical_over_zero (t : CompactH2 G) (ht : compactCup G sim t = 0)
    (ht' : projection G t = 0) : t = 0 := by
  have ht₀ := LinearMap.mem_ker.mpr ht'
  rw [exact_projection] at ht₀
  obtain ⟨x, rfl⟩ := ht₀
  have h := connecting_annihilates G sim kill x ht
  rw [exact_connecting] at h half
  have he := self_annihilating _ tate _ (connecting_isotropic G sim kill) half
  exact LinearMap.mem_ker.mp (he.symm ▸
    (show x ∈ (LinearMap.ker (connecting G)).dualAnnihilator.comap
      (localAdjoint G.action kill sim) from h))

include tate half in
theorem compact_injective_of_restriction (hr : Function.Injective (restrictionH2 G)) :
    Function.Injective (compactCup G sim) := by
  intro x y h
  apply sub_eq_zero.mp
  apply radical_over_zero G sim kill tate half
  · rw [map_sub, h, sub_self]
  · have mem : projection G (x-y) ∈ LinearMap.range (projection G) := ⟨_,rfl⟩
    rw [exact_restriction, LinearMap.mem_ker] at mem
    exact hr (mem.trans (map_zero _).symm)


end Selmer.ArithDual.Audit

#print axioms Selmer.ArithDual.Audit.exact_restriction
#print axioms Selmer.ArithDual.Audit.exact_projection
#print axioms Selmer.ArithDual.Audit.exact_connecting
#print axioms Selmer.ArithDual.Audit.self_annihilating
#print axioms Selmer.ArithDual.Audit.radical_over_zero
#print axioms Selmer.ArithDual.Audit.compact_injective_of_restriction
