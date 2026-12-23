import OAI.NumberTheory.Transcendence.Modularity.Def.LocalDuality
import OAI.NumberTheory.Transcendence.Modularity.Def.SieveUpgrade
import MRField.Release.Selmer.ArithDualLocal

/-!
# Local duality for a self-dual finite representation

Twist the sum of the Tate line and the representation by a cocycle.
Nullity of every cup lifts every 1-cocycle through this extension.
OAI's duality in degree two then splits the extension.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints.LocalCup
open Representation Module Function
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime]

/-- The part of local duality in degree two needed for the splitting argument. -/
structure TateTarget (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] where
  w : G →* (ZMod p)ˣ
  lc_w : IsLocallyConstant w
  dim : Nonempty (ZMod p ≃ₗ[ZMod p] H (line w))
  hom : ∀ {M : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M]
    {μ : Representation (ZMod p) G M}, IsLocallyConstant μ →
      Function.Bijective (hm (ℓ := μ) (μ := line w))

def ofBase [IsTopologicalGroup G] (v : Base p G) : TateTarget p G where
  w := v.w
  lc_w := v.lc_w
  dim := H_line v
  hom {_} _ _ _ {_} lc :=
    ⟨inj_hom v SESUpgrade.assemblyStep lc,sur_hom v SESUpgrade.assemblyStep lc⟩

instance [IsTopologicalGroup G] : Coe (Base p G) (TateTarget p G) := ⟨ofBase⟩

abbrev TateTarget.T (c : TateTarget p G) := line c.w

theorem TateTarget.lc_T (c : TateTarget p G) : IsLocallyConstant c.T := lc_line c.lc_w

variable {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  (b : TateTarget p G) {μ : Representation (ZMod p) G V}
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V)
  (sim : ∀ g x y, B (μ g x) (μ g y) = b.T g (B x y))
local notation "k" => ZMod p
local infix:25 " ⟶ " => IntertwiningMap

def op (r : Module.End k k) (a : Module.End k V) (u : V) : Module.End k (k × V) where
  toFun v := (r v.1 + B u (a v.2), a v.2)
  map_add' := by intros; simp [add_add_add_comm]
  map_smul' := by intros; simp [smul_add,-smul_eq_mul]

include sim in
def extension (z : Z μ) : Representation k G (k × V) where
  toFun g := op B (b.T g) (μ g) (z.val g)
  map_one' := by
    have e : z.val 1 = 0 := by simpa using z.2.2 1 1
    exact LinearMap.ext fun v => by simp [op,e]
  map_mul' g h := LinearMap.ext fun v => by
    simp [op,z.2.2,sim,add_assoc]

def incl (z : Z μ) : b.T ⟶ extension b B sim z :=
  ⟨LinearMap.inl _ _ _, fun _ => LinearMap.ext fun _ => by simp [extension,op]⟩

def proj (z : Z μ) : extension b B sim z ⟶ μ :=
  ⟨LinearMap.snd _ _ _, fun _ => rfl⟩

theorem seq (lc : IsLocallyConstant μ) (z : Z μ) :
    SES (incl b B sim z) (proj b B sim z) where
  lc := (b.lc_T.comp₂ lc Prod.mk).comp₂ z.2.1 (fun f u => op B f.1 f.2 u)
  inj _ _ h := congrArg Prod.fst h
  exact v := ⟨fun h => ⟨v.1, Prod.ext rfl (show 0 = v.2 from h.symm)⟩, by rintro ⟨a,rfl⟩; rfl⟩
  surj y := ⟨(0,y),rfl⟩

theorem lift (z y : Z μ) (a : G → k) (lc : IsLocallyConstant a)
    (e : ∀ g h, b.T g (a h) - a (g*h) + a g = B (z.val g) (μ g (y.val h))) :
    ∃ w, zm (proj b B sim z) w = y := by
  refine ⟨⟨fun g => (-a g,y.val g), lc.comp₂ y.2.1 (fun c v => (-c,v)), ?_⟩,rfl⟩
  intro g h
  refine Prod.ext ?_ (y.2.2 g h)
  change -a (g*h) = b.T g (-a h) + B (z.val g) (μ g (y.val h)) + -a g
  rw [← e,map_neg]
  abel

variable [IsTopologicalGroup G] [Finite V]

include sim in
theorem radical (lc : IsLocallyConstant μ) (z : Z μ)
    (null : ∀ y : Z μ, ∃ a : G → k, IsLocallyConstant a ∧
      ∀ g h, b.T g (a h) - a (g*h) + a g = B (z.val g) (μ g (y.val h))) :
    ∃ t : V, ∀ g, z.val g = μ g t - t := by
  have s := seq b B sim lc z
  have hinj : Injective (hm (incl b B sim z)) := by
    refine (injective_iff_map_eq_zero _).mpr fun v e => ?_
    obtain ⟨y,rfl⟩ := (s.exact_δh v).mp e
    obtain ⟨a,ha,he⟩ := null y
    exact (s.exact_zδ y).mpr (lift b B sim z y a ha he)
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨f,rfl⟩ := (b.hom s.lc).2 r
  have left : f.comp (incl b B sim z) = .id b.T := by
    apply (b.hom b.lc_T).1
    refine LinearMap.ext fun v => ?_
    rw [hm_comp,hm_id]
    exact DFunLike.congr_fun hr v
  obtain ⟨t,ht⟩ := B.surjective (f.toLinearMap.comp (LinearMap.inr _ _ _))
  have e (a : k) (v : V) : f (a,v) = a + B t v := by
    have he : f (a,0) = a := DFunLike.congr_fun left a
    rw [show (a,v) = (a,0) + ((0,v) : k × V) by simp,map_add,he,ht]
    rfl
  refine ⟨t,fun g => ?_⟩
  apply B.injective
  refine LinearMap.ext fun x => ?_
  let y := μ g⁻¹ x
  have hy : μ g y = x := by simp [y]
  have hh := act f g (0,y)
  change f (b.T g 0 + B (z.val g) (μ g y), μ g y) = b.T g (f (0,y)) at hh
  rw [map_zero,zero_add,e,e,zero_add,← sim,hy] at hh
  rw [map_sub,LinearMap.sub_apply,← hh,add_sub_cancel_right]

open Selmer Primitive ResidualRows ScalarRealization ArithDual

omit [IsTopologicalGroup G] [Finite V] in
theorem cycles_eq (μ : Representation k G V) :
    placeCycles μ (𝓝) = Z μ := by
  ext x
  rw [mem_Z]
  exact and_congr (IsLocallyConstant.iff_eventually_eq _).symm Iff.rfl

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {form : Translation.Form (ZMod p) V} {χ : G →* ZMod p}
  (lc : LC₁ (𝓝) μ) (H : Conditions χ (𝓝))
  (scale : ∀ g x y, form.pair (μ g x) (μ g y) = χ g * form.pair x y)

/-- Nondegeneracy for the archive's actual continuous local cup product.
No scalar reciprocity or transfer hypothesis is used. -/
theorem injective (pair : ∀ x y, B x y = form.pair x y)
    (agree : ∀ g, χ g = (b.w g).val) :
    Function.Injective (localCup lc H scale) := by
  have hs : ∀ g x y, B (μ g x) (μ g y) = b.T g (B x y) := by
    intro g x y
    rw [pair,pair,scale,agree]
    rfl
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  obtain ⟨x,rfl⟩ := (placeBoundaries μ (𝓝)).mkQ_surjective c
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  let z : Z μ := ⟨x.val,by rw [← cycles_eq]; exact x.property⟩
  suffices ∃ t : V, ∀ g, z.val g = μ g t - t by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,funext ht⟩
  refine radical b B hs ((IsLocallyConstant.iff_eventually_eq _).mpr lc) z fun y => ?_
  let w : placeCycles μ (𝓝) := ⟨y.val,by rw [cycles_eq]; exact y.property⟩
  have zero : H.cls (localCycle lc scale x w) = 0 :=
    LinearMap.congr_fun hc ((placeBoundaries μ (𝓝)).mkQ w)
  obtain ⟨a,ha,he⟩ := (H.cls_zero _).mp zero
  refine ⟨a,(IsLocallyConstant.iff_eventually_eq _).mpr ha,fun g h => ?_⟩
  rw [pair]
  change (b.w g).val * a h - a (g*h) + a g = _
  rw [← agree]
  exact congrFun (congrFun he g) h

end ECPoints.LocalCup

#print axioms ECPoints.LocalCup.radical
#print axioms ECPoints.LocalCup.injective
