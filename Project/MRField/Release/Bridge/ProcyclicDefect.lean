import MRField.Release.Bridge.ProcyclicTame
import MRField.Release.Bridge.CyclicDescent

/-!
# Divisor representatives of the kernel of inflation

A representative consists of an absolute primitive of a cocycle from
the quotient and the valuations read off on outside inertia. Every
finite divisor occurs by the mixed product laws for eta. The zero
criterion is principality modulo p and S. No roots-of-unity hypothesis
is made, and these kernel results also apply at p = 2.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization
open Cyclic
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

local notation "π" => QuotientGroup.mk' (ramKernel S)
local notation "k" => ZMod p
local notation "C" => quotientConditions S away

/-- A mod-p divisor, specified away from S, realized by an absolute
primitive of a class on the restricted group. -/
def Models (x : (C).H2) (D : FinPlace K → k) : Prop :=
  ∃ (z : cycles (quotientTate S p away) (𝓝)) (f : GK K → k),
    (C).cls z = x ∧ LC₁ (𝓝) f ∧ f 1 = 0 ∧
    s1 (tateLine K p) f = (fun g h => z.val (π g) (π h)) ∧
    ∀ v ∉ S, ∀ i ∈ inertiaGroup v, f i = D v * tame p v i

/-- The usual principal divisor relation modulo p, ignoring S. -/
def Principal (D : FinPlace K → k) : Prop :=
  ∃ a : Kˣ, ∀ v ∉ S, D v = (valuation v a : k)

namespace Models
variable {S away} {x y : (quotientConditions S away).H2}
  {D E : FinPlace K → ZMod p}

theorem inflate_zero (h : Models S away x D) : inflate S away x = 0 := by
  obtain ⟨z,f,rfl,hf,_,df,_⟩ := h
  exact ((absoluteConditions K p).cls_zero (pull π
    (fun _ => QuotientGroup.continuous_mk.continuousAt) (quotientTate S p away) z)).mpr
    ⟨f,hf,df⟩

theorem sub (hx : Models S away x D) (hy : Models S away y E) :
    Models S away (x-y) (D-E) := by
  obtain ⟨z,f,rfl,hf,h1,df,ef⟩ := hx
  obtain ⟨w,g,rfl,hg,g1,dg,eg⟩ := hy
  refine ⟨z-w,f-g,map_sub _ _ _,difference_lc hf hg,?_,?_,fun v hv i hi => ?_⟩
  · rw [Pi.sub_apply,h1,g1,sub_zero]
  · rw [difference_s1,df,dg]; rfl
  · rw [Pi.sub_apply,ef v hv i hi,eg v hv i hi,Pi.sub_apply,sub_mul]

theorem zero_iff (h : Models S away x D) : x = 0 ↔ Principal S D := by
  obtain ⟨z,f,rfl,hf,h1,df,ef⟩ := h
  have n : z.val 1 1 = 0 := (identity_value (r := π)
    (ψ := quotientTate S p away) df).symm.trans h1
  rw [Conditions.cls_zero]
  constructor
  · rintro ⟨b,hb,db⟩
    have b1 : b 1 = 0 := by
      have he := congrFun (congrFun db 1) 1
      simpa only [d₁,map_one,one_mul,sub_self,zero_add,n] using he
    have lc : LC₁ (𝓝) (b ∘ π) :=
      fun g => QuotientGroup.continuous_mk.continuousAt (hb (π g))
    have dc : s1 (tateLine K p) (f - b ∘ π) = 0 := by
      change s1 ((quotientTate S p away).comp π) _ = _
      rw [difference_s1,restrict_s1]
      change s1 (quotientTate S p away) b = _ at db
      rw [db]
      exact sub_eq_zero.mpr df
    obtain ⟨a,ha⟩ := kummer_on_kernel (difference_lc hf lc) dc
    refine ⟨a,fun v hv => ?_⟩
    obtain ⟨i,hi,ne⟩ := tame_nonzero p v
    have hi1 : π i = 1 := (QuotientGroup.eq_one_iff _).mpr
      (inertiaGroup_le_ramKernel S hv hi)
    have e := ha i (inertia_tate (away v hv) hi)
    rw [Pi.sub_apply,Function.comp_apply,hi1,b1,sub_zero,
      ef v hv i hi,cocycle_tame (away v hv) a hi] at e
    exact mul_right_cancel₀ ne e
  · rintro ⟨a,ha⟩
    have dc : s1 (tateLine K p) (f - Kummer.cocycle p a) =
        fun g h => z.val (π g) (π h) := by
      rw [difference_s1,Kummer.closed,sub_zero,df]
    obtain ⟨b,hb,db,_⟩ := scalar_descent_at_places S (χ := quotientTate S p away)
      n (difference_lc hf (Kummer.lc p a)) dc (fun v hv i hi => by
        rw [Pi.sub_apply,ef v hv i hi,ha v hv,cocycle_tame (away v hv) a hi,sub_self])
    exact ⟨b,hb,db⟩

theorem eq_iff (hx : Models S away x D) (hy : Models S away y E) :
    x = y ↔ Principal S (D-E) :=
  sub_eq_zero.symm.trans (hx.sub hy).zero_iff

end Models

/-- Every finite divisor has a transgressed class. -/
theorem transgress (D : FinPlace K → k) (fin : {v | D v ≠ 0}.Finite) :
    ∃ x : (C).H2, Models S away x D := by
  let d : FinPlace K → ℤ := fun v => (D v).val
  have hd : {v | d v ≠ 0}.Finite := fin.subset fun v hv e =>
    hv (by change D v = 0 at e; simp [d,e])
  obtain ⟨R⟩ := DivisorRoot.exists_of_finite p d hd
  have hc := (absoluteConditions K p).cob_mem R.eta R.eta_lc
  obtain ⟨hz,hz'⟩ := mem_cycles.mp hc
  have mixed (i : GK K) (hi : i ∈ ramKernel S) (g : GK K) :
      s1 (tateLine K p) R.eta i g = 0 ∧ s1 (tateLine K p) R.eta g i = 0 := by
    have ei := MonoidHom.mem_ker.mp (ramKernel_tate S p away hi)
    rw [s1,s1,ei,one_mul,R.eta_left away hi,R.eta_right away g hi]
    constructor <;> abel
  obtain ⟨z,hz⟩ := descend_gks S away hz hz' mixed
  refine ⟨(C).cls z,z,R.eta,rfl,R.eta_lc,R.eta_one,(funext₂ hz).symm,
    fun v hv i hi => ?_⟩
  rw [eta_tame away R hv hi]
  simp only [d,Int.cast_natCast,ZMod.natCast_zmod_val]

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.Models.eq_iff
#print axioms ECPoints.Global.Procyclic.Defect.transgress
