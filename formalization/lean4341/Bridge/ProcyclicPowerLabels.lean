import Bridge.CurveField
import Mathlib.RingTheory.Etale.Field
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# The finite étale cover with labelled sheets of a cyclic character

The zero character gives the split algebra. A surjective character gives
the Galois field cut out by its kernel. In both cases the deck action
and the absolute action are specified on the same labelling.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 230000

namespace ECPoints.Global.RelativeVariety
open OAI.NumberTheory.RankCircuits.XL North Reef
open Selmer.Primitive
open Function Filter Topology
open scoped Fin.CommRing Classical

variable (N : ℕ) [NeZero N] (α : Additive North.GQ →+ Fin N)

structure Labels where
  L : Type
  [ring : CommRing L]
  [alg : Algebra ℚ L]
  [small : Module.Finite ℚ L]
  [etale : Algebra.Etale ℚ L]
  rank : Module.finrank ℚ L = N
  δ : L →ₐ[ℚ] L
  sheet : Fin N → L →+* North.QB
  injective : Injective sheet
  step (i) (x) : sheet i (δ x) = sheet (i+1) x
  action (g : North.GQ) (i) (x) : g (sheet i x) = sheet (i + α (.ofMul g)) x

attribute [instance] Labels.ring Labels.alg Labels.small Labels.etale

variable {N α}

theorem Labels.full (Y : Labels N α) {K : Type} [Field K] (j : North.QB →+* K)
    (b : Y.L →+* K) : ∃! i, j.comp (Y.sheet i) = b := by
  let := j.toAlgebra
  let : Algebra ℚ K := (j.comp (algebraMap ℚ North.QB)).toAlgebra
  let t (i) := (j.comp (Y.sheet i)).toRatAlgHom
  have inj : Injective t := by
    intro i i' h
    exact Y.injective (RingHom.ext fun x => j.injective (DFunLike.congr_fun h x))
  have sur : Surjective t := (inj.bijective_of_nat_card_le (by
    rw [Nat.card_fin]
    exact (card_algHom_le_finrank ℚ Y.L K).trans_eq Y.rank)).2
  obtain ⟨i,hi⟩ := sur b.toRatAlgHom
  exact ⟨i,congrArg AlgHom.toRingHom hi,
    fun k hk => inj ((congrArg RingHom.toRatAlgHom hk).trans hi.symm)⟩

variable (N)

def split : Labels N 0 where
  L := Fin N → ℚ
  rank := by rw [Module.finrank_pi,Fintype.card_fin]
  δ := AlgHom.pi fun i => Pi.evalAlgHom ℚ (fun _ : Fin N => ℚ) (i+1)
  sheet i := (algebraMap ℚ North.QB).comp (Pi.evalRingHom (fun _ : Fin N => ℚ) i)
  injective := by
    intro i j h
    by_contra hn
    have he := DFunLike.congr_fun h (Pi.single i 1)
    change algebraMap ℚ North.QB ((Pi.single i 1 : Fin N → ℚ) i) =
      algebraMap ℚ North.QB ((Pi.single i 1 : Fin N → ℚ) j) at he
    rw [Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm hn),map_one,map_zero] at he
    exact one_ne_zero he
  step _ _ := rfl
  action g i x := by
    rw [AddMonoidHom.zero_apply,add_zero]
    exact g.commutes _



variable (α)
open ECPoints.Curve.Record

variable (lc : LC₁ (𝓝) (fun g => α (.ofMul g)))

def cyclic : North.GQ →* Multiplicative (Fin N) :=
  AddMonoidHom.toMultiplicativeRight α

include lc in
lemma cyclic_lc : IsLocallyConstant (cyclic N α) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
    (lc g).mono fun _ h => congrArg Multiplicative.ofAdd h

lemma cyclic_surjective (h : Surjective α) : Surjective (cyclic N α) := by
  intro b
  obtain ⟨x,hx⟩ := h b.toAdd
  exact ⟨x.toMul,congrArg Multiplicative.ofAdd hx⟩

local notation "q₀" => cyclic N α
local notation "L₀" => cut (q₀)

include lc in
theorem cyclic_degree (h : Surjective α) : Module.finrank ℚ (L₀) = N := by
  rw [cut_degree _ (cyclic_lc N α lc),MonoidHom.range_eq_top.mpr (cyclic_surjective N α h),
    Subgroup.card_top,Nat.card_congr Multiplicative.toAdd,Nat.card_fin]

include lc in
theorem cyclic_gal (h : Surjective α) :
    letI := (cut_galois (q₀) (cyclic_lc N α lc)).2
    ∃ e : Multiplicative (Fin N) ≃* Gal((L₀)/ℚ),
      ∀ g : North.GQ, e ((q₀) g) = AlgEquiv.restrictNormalHom (L₀) g := by
  let := (cut_galois (q₀) (cyclic_lc N α lc)).2
  let e := QuotientGroup.quotientKerEquivOfSurjective (q₀) (cyclic_surjective N α h)
  let U := closedKernel (q₀) (cyclic_lc N α lc)
  let _ : U.toSubgroup.Normal := inferInstanceAs (q₀).ker.Normal
  let f := InfiniteGalois.normalAutEquivQuotient U
  refine ⟨e.symm.trans f,fun g => ?_⟩
  change f (e.symm (e (g : North.GQ ⧸ (q₀).ker))) = f (g : North.GQ ⧸ (q₀).ker)
  rw [MulEquiv.symm_apply_apply]

include lc in
theorem labels (hz : Surjective α) : Nonempty (Labels N α) := by
  let := (cut_galois (q₀) (cyclic_lc N α lc)).2
  let := (cut_galois (q₀) (cyclic_lc N α lc)).1
  have het : Algebra.Etale ℚ (L₀) := .mk (Algebra.FormallyEtale.of_isSeparable _ _)
    (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
  obtain ⟨e,he⟩ := cyclic_gal N α lc hz
  let u (i : Fin N) := e (.ofAdd i)
  refine ⟨{ L := L₀
            rank := cyclic_degree N α lc hz
            δ := (u 1).toAlgHom
            sheet := fun i => (L₀).val.toRingHom.comp (u i).toRingHom
            injective := ?_
            step := ?_
            action := ?_ }⟩
  · intro i j h
    have eq : u i = u j :=
      AlgEquiv.ext fun x => Subtype.ext (DFunLike.congr_fun h x)
    exact congrArg Multiplicative.toAdd (e.injective eq)
  · intro i x
    rw [show u (i+1) = u i * u 1 from map_mul e (.ofAdd i) (.ofAdd 1)]
    rfl
  · intro g i x
    have h1 : g (u i x) = (e ((q₀) g) (u i x) : (L₀)) := by
      rw [he]
      exact (AlgEquiv.restrictNormalHom_apply (L₀) g _).symm
    change g (u i x) = (u (i + α (.ofMul g)) x : (L₀))
    rw [h1,add_comm,show u (α (.ofMul g)+i) = e ((q₀) g) * u i from
      map_mul e ((q₀) g) (.ofAdd i)]
    rfl

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.Labels.full
#print axioms ECPoints.Global.RelativeVariety.cyclic_gal
#print axioms ECPoints.Global.RelativeVariety.labels
