import Bridge.ProcyclicPowerLabels
import Mathlib.GroupTheory.Coset.Card

/-!
# Labelling the cosets for a character of arbitrary image

The first coordinate is constant on the Galois orbit. The second,
relative to any fixed section, records the position in that orbit.
Translation by one includes the change of section.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4700

namespace ECPoints.Global.RelativeVariety.Induced
open OAI.NumberTheory.RankCircuits.XL North Reef
open Selmer.Primitive ECPoints.Curve.Record
open Function Filter Topology
open scoped Fin.CommRing Classical

section Quotient
variable {G : Type} [AddCommGroup G] (H : AddSubgroup G)
local notation "u" => QuotientAddGroup.mk' H

def repr (j : G ⧸ H) : G := (QuotientAddGroup.mk'_surjective H j).choose

lemma repr_mk (j : G ⧸ H) : (u) (repr H j) = j :=
  (QuotientAddGroup.mk'_surjective H j).choose_spec

def pos (i : G) : H :=
  ⟨i - repr H ((u) i),by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change (u) _ = 0
    rw [map_sub,repr_mk,sub_self]⟩

lemma repr_pos (i : G) : repr H ((u) i) + (pos H i).val = i :=
  add_sub_cancel _ _

lemma pos_injective {i j : G} (e : (u) i = (u) j) (f : pos H i = pos H j) : i = j :=
  (repr_pos H i).symm.trans ((congrArg₂ (· + ·) (congrArg (repr H) e)
    (congrArg Subtype.val f)).trans (repr_pos H j))

lemma mk_add (i : G) (b : H) : (u) (i + b.val) = (u) i := by
  have e : (u) b.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr b.property
  rw [map_add,e,add_zero]

lemma pos_add (i : G) (b : H) : pos H (i + b.val) = b + pos H i := by
  apply Subtype.ext
  change i + b.val - repr H ((u) (i+b.val)) = b.val + (i - repr H ((u) i))
  rw [mk_add]
  abel

def carry (j : G ⧸ H) (d : G) : H := pos H (repr H j + d)

lemma pos_step (i d : G) : pos H (i+d) = pos H i + carry H ((u) i) d := by
  apply Subtype.ext
  change i+d-repr H ((u) (i+d)) = i-repr H ((u) i) +
    (repr H ((u) i) + d - repr H ((u) (repr H ((u) i) + d)))
  rw [map_add,map_add (u) (repr H _),repr_mk]
  abel

end Quotient

variable {N : ℕ} [NeZero N] (α : Additive North.GQ →+ Fin N)
local notation "H₀" => α.range
local notation "I₀" => Fin N ⧸ α.range
local notation "u₀" => QuotientAddGroup.mk' α.range

def orbit : North.GQ →* Multiplicative (H₀) :=
  AddMonoidHom.toMultiplicativeRight α.rangeRestrict

theorem orbit_surjective : Function.Surjective (orbit α) := by
  intro b
  obtain ⟨x,hx⟩ := α.rangeRestrict_surjective b.toAdd
  exact ⟨x.toMul,congrArg Multiplicative.ofAdd hx⟩

variable (lc : LC₁ (𝓝) (fun g => α (.ofMul g)))
include lc

theorem orbit_lc : IsLocallyConstant (orbit α) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
    (lc g).mono fun _ h => congrArg Multiplicative.ofAdd (Subtype.ext h)

local notation "L₀" => cut (orbit α)

theorem orbit_degree : Module.finrank ℚ (L₀) = Nat.card (H₀) := by
  rw [cut_degree _ (orbit_lc α lc),MonoidHom.range_eq_top.mpr (orbit_surjective α),
    Subgroup.card_top,Nat.card_congr Multiplicative.toAdd]


theorem induced_degree : Module.finrank ℚ ((I₀) → (L₀)) = N := by
  let := (cut_galois (orbit α) (orbit_lc α lc)).1
  have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup α.range
  rw [Nat.card_fin] at e
  rw [Module.finrank_pi_fintype]
  simp only [orbit_degree α lc,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [← Nat.card_eq_fintype_card]
  exact e.symm

theorem orbit_gal :
    letI := (cut_galois (orbit α) (orbit_lc α lc)).2
    ∃ e : Multiplicative (H₀) ≃* Gal((L₀)/ℚ),
      ∀ g : North.GQ, e (orbit α g) = AlgEquiv.restrictNormalHom (L₀) g := by
  let := (cut_galois (orbit α) (orbit_lc α lc)).2
  let e := QuotientGroup.quotientKerEquivOfSurjective (orbit α) (orbit_surjective α)
  let U := closedKernel (orbit α) (orbit_lc α lc)
  let _ : U.toSubgroup.Normal := inferInstanceAs (orbit α).ker.Normal
  let f := InfiniteGalois.normalAutEquivQuotient U
  refine ⟨e.symm.trans f,fun g => ?_⟩
  change f (e.symm (e (g : North.GQ ⧸ (orbit α).ker))) = f (g : North.GQ ⧸ (orbit α).ker)
  rw [MulEquiv.symm_apply_apply]

end ECPoints.Global.RelativeVariety.Induced

#print axioms ECPoints.Global.RelativeVariety.Induced.pos_step
#print axioms ECPoints.Global.RelativeVariety.Induced.induced_degree
#print axioms ECPoints.Global.RelativeVariety.Induced.orbit_gal
