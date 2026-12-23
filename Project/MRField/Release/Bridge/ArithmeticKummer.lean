import MRField.Release.Bridge.AbsoluteScalar
import OAI.NumberTheory.Transcendence.Arith.CFT.Kummer
import OAI.NumberTheory.Transcendence.Arith.LocalCoh.Kummer

/-!
# Cyclotomic Kummer cochains without adjoining the roots of unity

Use the root choice of CFT.Kummer and the coordinates of Shared.ModCyc.
The Kummer symbol over the ground field is a twisted cocycle. Its
restriction to inertia away from p is unchanged by local units.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4600

namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT.Kummer
open Selmer Selmer.Bar Selmer.Primitive Filter Topology

variable (K : IntermediateField ℚ ℂ) (p : ℕ)

/-- The prime-field Tate line on the absolute group. -/
def tateLine : GK K →* ZMod p :=
  (Units.coeHom (ZMod p)).comp ((modCyc p).comp (GK K).subtype)

theorem lc_tateLine : LC₁ (𝓝) (tateLine K p) := by
  intro g
  filter_upwards [(continuous_subtype_val.tendsto g).eventually
    ((isLocallyConstant_modCyc p).eventually_eq g.val)] with h hh using congrArg Units.val hh

namespace Kummer
variable {K} [NumberField K] [NeZero p] (a : Kˣ)

lemma value_pow (g : GK K) : value p a g ^ p = 1 := by
  rw [value,div_pow,← map_pow,root_pow,apply_inclQbar,
    div_self ((map_ne_zero _).mpr a.ne_zero)]

def cocycle (g : GK K) : ZMod p := (exists_tateChar (value_pow p a g)).choose

lemma char_eq (g : GK K) : tateChar p (cocycle p a g) = value p a g :=
  (exists_tateChar (value_pow p a g)).choose_spec

lemma lc : LC₁ (𝓝) (cocycle p a) := by
  intro g
  have h := eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (root p a)) g.val
  filter_upwards [(continuous_subtype_val.tendsto g).eventually h] with j hj
  apply injective_tateChar p
  rw [char_eq,char_eq,value,value,hj]

lemma closed : s1 (tateLine K p) (cocycle p a) = 0 := by
  funext g h
  have eq : cocycle p a (g*h) = tateLine K p g * cocycle p a h + cocycle p a g := by
    apply injective_tateChar p
    change tateChar p _ =
      tateChar p ((modCyc p g.val).val * cocycle p a h + cocycle p a g)
    rw [AddChar.map_add_eq_mul,← gal_tateChar,char_eq,char_eq,char_eq,
      value,value,value,map_div₀,div_mul_div_cancel₀ ((map_ne_zero g.val).mpr (root_ne (n := p) a))]
    rfl
  rw [s1,eq,Pi.zero_apply,Pi.zero_apply]
  abel

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

theorem char_local (g : localGal K ι) :
    ι (tateChar p (cocycle p a (resK K ι g))) =
      g.val (ι (root p a)) / ι (root p a) := by
  rw [char_eq,value,map_div₀,coe_resK,resQ_apply]

theorem trivial_of_unit (hn : ¬ℓ ∣ p)
    (ha : ‖ι (inclQbar K a)‖ = 1) (g : localGal K ι) (hg : g.val ∈ inertia ℓ) :
    cocycle p a (resK K ι g) = 0 := by
  apply injective_tateChar p
  apply ι.injective
  have he : ι (root p a) ^ p = ι (inclQbar K a) := by rw [← map_pow,root_pow]
  have hf : g.val (ι (root p a) ^ p) = ι (root p a) ^ p := by
    rw [he,← resQ_apply,← coe_resK K ι g,apply_inclQbar]
  rw [char_local,inertia_fix_of_unit hn hg (by rwa [he]) hf,
    div_self ((map_ne_zero _).mpr (root_ne a)),AddChar.map_zero_eq_one,map_one]

end Kummer

namespace Kummer
variable {K} [NumberField K] {p}
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

/-- Hilbert 90 in coordinates compatible with the specified embedding. -/
theorem local_witness {b : localGal K ι → ZMod p} (hb : LC₁ (𝓝) b)
    (d : s1 ((tateLine K p).comp (resK K ι)) b = 0) :
    ∃ x : (Qpbar ℓ)ˣ, (x.val ^ p ∈ localField K ι) ∧
      ∀ g : localGal K ι, ι (tateChar p (b g)) = g.val x.val / x.val := by
  let B : LocalCoh.Base ℓ (localGal K ι) :=
    ⟨(localGal K ι).subtype,(isOpen_localGal K ι).isOpenEmbedding_subtypeVal⟩
  let e : ZMod p → (Qpbar ℓ)ˣ := fun a =>
    Units.mk0 (ι (tateChar p a)) ((map_ne_zero _).mpr (tateChar_ne_zero a))
  have he := ((IsLocallyConstant.iff_eventually_eq _).mpr hb).comp e
  have mul (g h : localGal K ι) : e (b (g*h)) = B.act g (e (b h)) * e (b g) := by
    have eq := congrFun (congrFun d g) h
    change (modCyc p (resQ ι g)).val * b h - b (g*h) + b g = 0 at eq
    have hh : b (g*h) = (modCyc p (resQ ι g)).val * b h + b g := by
      rw [sub_add_eq_add_sub,sub_eq_zero] at eq
      exact eq.symm
    apply Units.ext
    change ι (tateChar p (b (g*h))) = g.val (ι (tateChar p (b h))) * ι (tateChar p (b g))
    rw [hh,AddChar.map_add_eq_mul,← gal_tateChar,map_mul,resQ_apply]
  obtain ⟨x,hx⟩ := B.h90 he mul
  have eq (g : localGal K ι) : ι (tateChar p (b g)) = g.val x.val / x.val :=
    (congrArg Units.val (hx g)).trans (Units.val_div_eq_div_val _ _)
  refine ⟨x,(mem_localField K ι).mpr ?_,eq⟩
  intro g hg
  have h := eq ⟨g,hg⟩
  rw [map_pow,← div_eq_one_iff_eq (pow_ne_zero p x.ne_zero),← div_pow,← h,
    ← map_pow,← AddChar.map_nsmul_eq_pow]
  simp

end Kummer
end ECPoints.Global

#print axioms ECPoints.Global.Kummer.closed
#print axioms ECPoints.Global.Kummer.local_witness
