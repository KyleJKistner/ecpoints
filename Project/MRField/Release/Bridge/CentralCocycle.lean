import MRField.Release.Bridge.CentralCharacter
import MRField.Release.Bridge.ProcyclicExtension

/-!
# Absolute detection of two-cocycles by all finite places

Use the archive differential on arbitrary locally constant cochains.
On the crossed group the identity has first coordinate -z(1,1), so the
kernel character must add z(1,1). A local primitive gives the section
with its negative as first coordinate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600

namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer.Bar Selmer.Primitive Topology Filter Procyclic Procyclic.Crossed

namespace ScalarCycle
variable {K : IntermediateField ℚ ℂ} {p : ℕ} {z : GK K → GK K → ZMod p}
  (C : Cycle (1 : GK K →* Module.End (ZMod p) (ZMod p)) z)

def base : Crossed C →* GQ := (GK K).subtype.comp (proj C)

theorem range_base : (base C).range = GK K := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩
    exact (proj C x).property
  · exact fun hg => ⟨mk C 0 ⟨g,hg⟩,rfl⟩

theorem ker_one (x : (base C).ker) : proj C x.val = 1 :=
  Subtype.ext x.property

theorem finite_ker [NeZero p] : Finite (base C).ker :=
  Finite.of_injective (fun x : (base C).ker => fst C x.val) fun x y he =>
    Subtype.ext (Crossed.ext C he ((ker_one C x).trans (ker_one C y).symm))

theorem central_ker : (base C).ker ≤ Subgroup.center (Crossed C) := by
  intro x hx
  have h : snd C x = 1 := ker_one C ⟨x,hx⟩
  refine Subgroup.mem_center_iff.mpr fun y => Crossed.ext C ?_ ?_
  · rw [fst_mul,fst_mul,h,C.one_left,C.one_right]
    change fst C y + fst C x + z 1 1 = fst C x + fst C y + z 1 1
    rw [add_comm (fst C y)]
  · rw [snd_mul,snd_mul,h,one_mul,mul_one]

def kernelChar : (base C).ker →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd (fst C x.val + z 1 1)
  map_one' := by
    change Multiplicative.ofAdd (-z 1 1 + z 1 1) = 1
    rw [neg_add_cancel]
    rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change fst C (x.val*y.val) + z 1 1 =
      (fst C x.val + z 1 1) + (fst C y.val + z 1 1)
    rw [fst_mul_proj,ker_one,ker_one]
    change fst C x.val + fst C y.val + z 1 1 + z 1 1 = _
    abel

theorem section_mul (g h : GK K) :
    mk C 0 g * mk C 0 h = mk C (z g h - z 1 1) 1 * mk C 0 (g*h) := by
  rw [mk_mul,mk_mul,one_mul,C.one_left (g*h),map_zero,map_zero,zero_add,zero_add,
    add_zero,sub_add_cancel]

variable [TopologicalSpace (ZMod p)] [DiscreteTopology (ZMod p)]

omit [DiscreteTopology (ZMod p)] in
theorem primitive_of_character (α : Crossed C →* Multiplicative (ZMod p))
    (ha : IsLocallyConstant α) (he : ∀ x : (base C).ker, α x = kernelChar C x) :
    ∃ b : GK K → ZMod p, LC₁ (𝓝) b ∧
      d1 (1 : GK K →* Module.End (ZMod p) (ZMod p)) b = z := by
  let b := fun g => (α (mk C 0 g)).toAdd
  refine ⟨b,fun g => ?_,funext fun g => funext fun h => ?_⟩
  · have hk := (IsLocallyConstant.iff_eventually_eq _).mp ha (mk C 0 g)
    filter_upwards [((continuous_mk C (a := fun _ : GK K => 0)
      continuous_const continuous_id).tendsto g).eventually hk] with x hx
    exact congrArg Multiplicative.toAdd hx
  · let k : (base C).ker := ⟨mk C (z g h - z 1 1) 1,rfl⟩
    have hh := congrArg α (section_mul C g h)
    rw [map_mul,map_mul,show α (mk C (z g h - z 1 1) 1) = kernelChar C k from he k] at hh
    have hm := congrArg Multiplicative.toAdd hh
    change b g + b h = (z g h - z 1 1 + z 1 1) + b (g*h) at hm
    rw [sub_add_cancel] at hm
    change b h - b (g*h) + b g = z g h
    rw [eq_sub_of_add_eq hm.symm]
    abel

theorem split_of_primitive {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
    (b : localGal K ι → ZMod p) (hb : LC₁ (𝓝) b)
    (hz : ∀ g h, b h - b (g*h) + b g = z (resK K ι g) (resK K ι h)) :
    SplitsAt (base C) K ι := by
  let t := fun g => mk C (-b g) (resK K ι g)
  have ht (g h) : t (g*h) = t g * t h := by
    unfold t
    rw [mk_mul,map_mul,← hz]
    congr 1
    change -b (g*h) = -b g + -b h + (b h - b (g*h) + b g)
    abel
  have hc := ((IsLocallyConstant.iff_eventually_eq _).mpr hb).continuous
  exact ⟨MonoidHom.mk' t ht,continuous_mk C hc.neg (continuous_resK K ι),fun _ => rfl⟩

end ScalarCycle

open ScalarCycle

/-- Over a field containing i and all p-th roots, scalar classes are
detected by their local restrictions. The prime can even be two here. -/
theorem absolute_trivial {K : IntermediateField ℚ ℂ} [NumberField K]
    {p : ℕ} (hp : p.Prime) (hi : Complex.I ∈ K) (hm : ∀ w : ℂ, w^p = 1 → w ∈ K)
    {z : GK K → GK K → ZMod p} (hz : LC₂ (𝓝) z)
    (hd : d2 (1 : GK K →* Module.End (ZMod p) (ZMod p)) z = 0)
    (loc : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
      ∃ b : localGal K ι → ZMod p, LC₁ (𝓝) b ∧
        ∀ g h, b h - b (g*h) + b g = z (resK K ι g) (resK K ι h)) :
    ∃ b : GK K → ZMod p, LC₁ (𝓝) b ∧
      d1 (1 : GK K →* Module.End (ZMod p) (ZMod p)) b = z := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : TopologicalSpace (ZMod p) := ⊥
  let : DiscreteTopology (ZMod p) := ⟨rfl⟩
  let C : Cycle (1 : GK K →* Module.End (ZMod p) (ZMod p)) z :=
    ⟨fun _ => Eventually.of_forall fun _ => rfl,hz,hd⟩
  let : Finite (base C).ker := finite_ker C
  have pc : Continuous (base C) := continuous_subtype_val.comp (continuous_proj C)
  have hs (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) : SplitsAt (base C) K ι := by
    obtain ⟨b,hb,he⟩ := loc ℓ ι
    exact split_of_primitive C ι b hb he
  obtain ⟨α,ha,he⟩ := character_lift (base C) pc (range_base C) (central_ker C)
    (kernelChar C) hi hm hp hs
  exact primitive_of_character C α ha he

end ECPoints.Global

#print axioms ECPoints.Global.absolute_trivial
