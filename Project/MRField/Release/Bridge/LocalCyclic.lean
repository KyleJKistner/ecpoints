import MRField.Release.Bridge.ArithmeticKummer
import MRField.Release.Bridge.TwoUpper
import OAI.NumberTheory.Transcendence.Arith.CFT.FieldLocal

/-!
# Restriction to the kernel of a local cyclic character

The local cyclotomic coefficient is the archive Tate line for *any*
embedding. A nonzero character kills the whole local degree-two space
on restriction to its kernel, without normalizing cocycles or requiring
roots of unity in the base field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
namespace ECPoints.Global.LocalCyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function
open Multiplicative
variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
local notation "G" => localGal K ι
local notation "k" => ZMod p
local notation "ψ" => MonoidHom.comp (tateLine K p) (resK K ι)

variable (K p) in
def base : ECPoints.Local.FieldBase p ℓ (localGal K ι) :=
  ⟨⟨(localGal K ι).subtype,(isOpen_localGal K ι).isOpenEmbedding_subtypeVal⟩⟩
local notation "B" => base K p ι

variable (p) in
lemma root_factor : ∃ s : k, s ≠ 0 ∧
    ∀ x : k, (Base.root ℓ p (s*x)).val = ι (tateChar p x) := by
  let a := Units.mk0 (ι (tateChar p 1)) ((map_ne_zero _).mpr (tateChar_ne_zero _))
  have ha : a ^ p = 1 := Units.ext (by
    change (ι (tateChar p 1))^p = (1 : Qpbar ℓ)
    rw [← map_pow,tateChar_pow,map_one])
  obtain ⟨s,hs⟩ := Base.exists_root ℓ p ha
  have e : (Base.root ℓ p s).val = ι (tateChar p 1) := congrArg Units.val hs
  refine ⟨s,?_,fun x => ?_⟩
  · intro h
    apply one_ne_zero (α := k)
    apply injective_tateChar p
    apply ι.injective
    rw [← e,h,AddChar.map_zero_eq_one,AddChar.map_zero_eq_one,map_one]
    rfl
  · have h1 : s*x = x.val • s := by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
    have h2 : x = x.val • (1 : k) := by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one]
    rw [h1,AddChar.map_nsmul_eq_pow,Units.val_pow_eq_pow_val,e,← map_pow,
      ← AddChar.map_nsmul_eq_pow,h2.symm]

variable (K p) in
lemma line_apply (g : localGal K ι) (x : k) :
    (B).T g x = ψ g * x := by
  obtain ⟨s,hs,e⟩ := root_factor p ι
  have ht : (B).T g (s*x) = s*(ψ g * x) := by
    apply Base.inj_root ℓ p
    rw [← ECPoints.Local.FieldBase.act_root]
    apply Units.ext
    rw [Base.act_val,e,e]
    change g.val (ι (tateChar p x)) = ι (tateChar p ((modCyc p (resQ ι g)).val * x))
    rw [← gal_tateChar,resQ_apply]
  apply mul_left_cancel₀ hs
  exact ((B).T g).map_smul s x |>.symm.trans ht

variable (y : localGal K ι →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)

def charCycle : Z (trivR k G) :=
  ⟨fun g => (y g).toAdd,
    ((IsLocallyConstant.iff_eventually_eq _).mpr hy).comp toAdd,fun g h => by
    change (y (g*h)).toAdd = (y h).toAdd + (y g).toAdd
    rw [map_mul,add_comm]
    rfl⟩

omit [NumberField K] in
lemma char_ne (hn : y ≠ 1) : charCycle ι y hy ≠ 0 := by
  intro e
  apply hn
  exact MonoidHom.ext fun g => congrArg ofAdd (congrFun (congrArg Subtype.val e) g)

lemma cycle₂ {z : G → G → k} (hz : LC₂ (𝓝) z) (hd : s2 ψ z = 0) :
    z ∈ Z2 (B).T := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨g,h⟩
    obtain ⟨U,hU,V,hV,hs⟩ := hz g h
    rw [nhds_prod_eq]
    exact mem_prod_iff.mpr ⟨U,hU,V,hV,fun p hp => hs _ hp.1 _ hp.2⟩
  · intro g h i
    have eq : ψ g * z h i - z (g*h) i + z g (h*i) - z g h = 0 :=
      congrFun (congrFun (congrFun hd g) h) i
    rw [line_apply]
    rw [sub_add_eq_add_sub,sub_sub,sub_eq_zero] at eq
    exact eq

include hy in
theorem decompose (hn : y ≠ 1) {z : G → G → k} (hz : LC₂ (𝓝) z) (hd : s2 ψ z = 0) :
    ∃ x : Z (B).T, ∃ b : G → k, LC₁ (𝓝) b ∧
      ∀ g h, s1 ψ b g h = z g h - x.val g * (y h).toAdd := by
  let c : Z2 (B).T := ⟨z,cycle₂ ι hz hd⟩
  obtain ⟨u,hu⟩ := ECPoints.Local.FieldBase.cup_ne (B) (char_ne ι y hy hn)
  obtain ⟨a,ha⟩ := ECPoints.Local.Top.bound (B) (y := cls (B).T c) hu
  let x := a • u
  have e : cls (B).T (c - cu (B).T x (charCycle ι y hy)) = 0 := by
    rw [map_sub,sub_eq_zero]
    change cls (B).T c = cup (B).T (a • u) _
    rw [map_smul,LinearMap.smul_apply,ha]
  obtain ⟨b,hb,db⟩ := (cls_eq_zero _).mp e
  refine ⟨x,b,(IsLocallyConstant.iff_eventually_eq _).mp hb,fun g h => ?_⟩
  have he : (B).T g (b h) - b (g*h) + b g = z g h - (y h).toAdd * x.val g :=
    congrFun (congrFun db g) h
  rwa [line_apply,mul_comm (y h).toAdd] at he

include hy in
theorem restrict_kernel (hn : y ≠ 1) {z : G → G → k} (hz : LC₂ (𝓝) z) (hd : s2 ψ z = 0) :
    ∃ b : y.ker → k, LC₁ (𝓝) b ∧
      s1 ((ψ).comp y.ker.subtype) b = fun g h => z g.val h.val := by
  obtain ⟨x,b,hb,he⟩ := decompose ι y hy hn hz hd
  refine ⟨b ∘ y.ker.subtype,
    fun g => (continuous_subtype_val.tendsto g).eventually (hb g.val),?_⟩
  funext g h
  have hx : (y h.val).toAdd = 0 := congrArg toAdd (MonoidHom.mem_ker.mp h.property)
  have eq := he g.val h.val
  rw [hx,mul_zero,sub_zero] at eq
  exact eq

end ECPoints.Global.LocalCyclic
#print axioms ECPoints.Global.LocalCyclic.restrict_kernel
