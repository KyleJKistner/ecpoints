import Bridge.NorthSurjective
import Bridge.CurveInertia

/-!
# Cyclic number fields in a family of paired specializations

Surjectivity supplies degree p. Prescribing the baseline and the
signed switch coordinates separates the kernels themselves, hence
also separates the corresponding unmarked fields. The two members
of each pair have complementary tests for ramification. All other
inertia characters are inherited from the starting character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Additive Selmer.Primitive

open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame.Arithmetic
namespace Pairs
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {t : Set Nat.Primes} {ι : Type} (B : Pairs E p t ι)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))
local notation "R" => GKS (supQ B.support)
local notation "F" => Fin p.val

variable [Fintype ι]
open scoped Fin.CommRing

variable (e : ι → Fin p.val)
local notation "ψ" => total (B.base χ) B.delta e

def cyclic : North.GQ →* Multiplicative (ZMod p) :=
  (MonoidHom.toAdditiveLeft.symm ((ZMod.finEquiv p).toAddMonoidHom.comp (ψ))).comp
    (π B.support)

lemma cyclic_value (g : North.GQ) :
    (B.cyclic χ e g).toAdd = ZMod.finEquiv p ((ψ) (ofMul (π B.support g))) := rfl

lemma cyclic_one (g : North.GQ) :
    B.cyclic χ e g = 1 ↔ (ψ) (ofMul (π B.support g)) = 0 := by
  rw [← Multiplicative.toAdd.injective.eq_iff,cyclic_value,show Multiplicative.toAdd (1 : Multiplicative (ZMod p)) = 0 from rfl,
    map_eq_zero_iff _ (ZMod.finEquiv p).injective]

lemma cyclic_loc (q : Nat.Primes) (j : North.GLoc q) :
    B.cyclic χ e (North.loc q j) = 1 ↔ (ψ) (ofMul (Prime.loc point B.support q j)) = 0 := by
  rw [cyclic_one,loc_square]

include hc in
theorem cyclic_lc : IsLocallyConstant (B.cyclic χ e) :=
  (((IsLocallyConstant.iff_eventually_eq _).mpr (B.total_lc χ hc e)).comp_continuous
    (π_continuous B.support)).comp (fun y => Multiplicative.ofAdd (ZMod.finEquiv p y))

theorem cyclic_onto (i : ι) : Surjective (B.cyclic χ e) := by
  intro x
  obtain ⟨a,ha⟩ := B.total_onto χ i e ((ZMod.finEquiv p).symm x.toAdd)
  obtain ⟨g,hg⟩ := π_surjective B.support a.toMul
  refine ⟨g,Multiplicative.toAdd.injective ?_⟩
  rw [cyclic_value,hg,ofMul_toMul,ha,RingEquiv.apply_symm_apply]

abbrev extension := Record.cut (B.cyclic χ e)

include hc

theorem extension_finite : FiniteDimensional ℚ (B.extension χ e) :=
  (Record.cut_galois _ (B.cyclic_lc χ hc e)).1

theorem extension_numberField : NumberField (B.extension χ e) := by
  let _ := B.extension_finite χ hc e
  exact NumberField.of_module_finite ℚ _

theorem extension_galois : IsGalois ℚ (B.extension χ e) :=
  (Record.cut_galois _ (B.cyclic_lc χ hc e)).2

theorem extension_degree (i : ι) : Module.finrank ℚ (B.extension χ e) = p.val := by
  rw [extension,Record.cut_degree _ (B.cyclic_lc χ hc e),
    MonoidHom.range_eq_top.mpr (B.cyclic_onto χ e i),Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]

theorem extension_cyclic (i : ι) : IsCyclic Gal((B.extension χ e)/ℚ) := by
  let _ := B.extension_finite χ hc e
  let _ := B.extension_galois χ hc e
  exact isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank ℚ _).trans
    (B.extension_degree χ hc e i))

theorem unram_iff [NumberField (B.extension χ e)] (q : Nat.Primes) :
    Unram (B.extension χ e) q ↔
      ∀ j ∈ North.inertia q, (ψ) (ofMul (Prime.loc point B.support q j)) = 0 := by
  rw [Record.unram_iff_ker _ (B.cyclic_lc χ hc e)]
  exact forall_congr' fun j => forall_congr' fun _ => B.cyclic_loc χ e q j

theorem first_unram [NumberField (B.extension χ e)] (i : ι) :
    Unram (B.extension χ e) (B.first i).q ↔ e i = 1 := by
  rw [B.unram_iff χ hc e]
  simpa only [not_exists,not_and,not_not] using not_congr (B.first_ramifies χ e i)

theorem second_unram [NumberField (B.extension χ e)] (i : ι) :
    Unram (B.extension χ e) (B.second i).q ↔ e i = 0 := by
  rw [B.unram_iff χ hc e]
  simpa only [not_exists,not_and,not_not] using not_congr (B.second_ramifies χ e i)

theorem other_unram [NumberField (B.extension χ e)] {q : Nat.Primes} (h : q ∉ B.selected) :
    Unram (B.extension χ e) q ↔
      ∀ j ∈ North.inertia q, χ (ofMul (Prime.loc point t q j)) = 0 := by
  rw [B.unram_iff χ hc e]
  exact forall_congr' fun j => forall_congr' fun hj =>
    iff_of_eq (congrArg (· = 0) (B.other_inertia χ e h hj))

theorem outside_unram [NumberField (B.extension χ e)] {q : Nat.Primes} (h : q ∉ B.support) :
    Unram (B.extension χ e) q :=
  (B.other_unram χ hc e (fun hq => h (Or.inr hq))).mpr
    (fun _ hj => old_inertia χ (fun hq => h (B.subset hq)) hj)

omit hc
variable {c d : ι → Fin p.val}

lemma one_coordinate (i : ι) (x y : F) (g : R) (hx : B.base χ (ofMul g) = x)
    (hw : ν B.delta g = Multiplicative.ofAdd (Pi.single i y)) :
    (ψ) (ofMul g) = x - e i * y := by
  have h (j : ι) : B.delta j (ofMul g) = -(Pi.single i y : ι → F) j := by
    have h' : -(B.delta j (ofMul g)) = (Pi.single i y : ι → F) j :=
      congrFun (congrArg Multiplicative.toAdd hw) j
    rw [← h',neg_neg]
  rw [total_apply,hx,Finset.sum_eq_single i]
  · rw [h,Pi.single_eq_same,mul_neg,sub_eq_add_neg]
  · intro j _ hji
    rw [h,Pi.single_eq_of_ne hji,neg_zero,mul_zero]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

/-- Two different specializations have independent values even after the
entire old restricted automorphism is prescribed. -/
theorem two_joint (ne : c ≠ d) (h : GKS (supQ t)) (a b : F) :
    ∃ g : R, Prime.project B.subset g = h ∧
      total (B.base χ) B.delta c (ofMul g) = a ∧
      total (B.base χ) B.delta d (ofMul g) = b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨y,hy⟩ := scalar_onto (c i - d i) (sub_ne_zero.mpr hi) (b - a)
  obtain ⟨g,hg,hx,hw⟩ := B.joint χ i h (a + c i * y) (Multiplicative.ofAdd (Pi.single i y))
  refine ⟨g,hg,?_,?_⟩
  · rw [B.one_coordinate χ c i _ _ _ hx hw,add_sub_cancel_right]
  · rw [B.one_coordinate χ d i _ _ _ hx hw,add_sub_assoc,← sub_mul,hy,add_sub_cancel]

local notation "C" => Multiplicative (ZMod p)

theorem two_lift (ne : c ≠ d) (h : GKS (supQ t)) (a b : C) :
    ∃ g : North.GQ, π t g = h ∧ B.cyclic χ c g = a ∧ B.cyclic χ d g = b := by
  obtain ⟨x,hx,ha,hb⟩ := B.two_joint χ ne h
    ((ZMod.finEquiv p).symm a.toAdd) ((ZMod.finEquiv p).symm b.toAdd)
  obtain ⟨g,hg⟩ := π_surjective B.support x
  refine ⟨g,?_,Multiplicative.toAdd.injective ?_,Multiplicative.toAdd.injective ?_⟩
  · change Prime.project B.subset (π B.support g) = h
    rw [hg,hx]
  · rw [cyclic_value,hg,ha,RingEquiv.apply_symm_apply]
  · rw [cyclic_value,hg,hb,RingEquiv.apply_symm_apply]

theorem two_onto (ne : c ≠ d) :
    Surjective ((B.cyclic χ c).prod (B.cyclic χ d)) := by
  rintro ⟨a,b⟩
  obtain ⟨g,_,ha,hb⟩ := B.two_lift χ ne 1 a b
  exact ⟨g,Prod.ext ha hb⟩

include hc

theorem extension_injective : Injective (B.extension χ) := by
  intro c d he
  by_contra ne
  obtain ⟨g,_,h0,h1⟩ := B.two_lift χ ne 1 1 (Multiplicative.ofAdd 1)
  have he' := congrArg IntermediateField.fixingSubgroup he
  rw [extension,extension,Record.cut_fixing _ (B.cyclic_lc χ hc c),
    Record.cut_fixing _ (B.cyclic_lc χ hc d)] at he'
  have h : g ∈ (B.cyclic χ d).ker := he' ▸ (MonoidHom.mem_ker.mpr h0)
  exact one_ne_zero (α := ZMod p) (congrArg Multiplicative.toAdd
    (h1.symm.trans (MonoidHom.mem_ker.mp h)))

theorem composite_degree (ne : c ≠ d) :
    Module.finrank ℚ ↥(B.extension χ c ⊔ B.extension χ d) = p.val ^ 2 := by
  have he : B.extension χ c ⊔ B.extension χ d =
      Record.cut ((B.cyclic χ c).prod (B.cyclic χ d)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (B.extension χ c ⊔ B.extension χ d),
      IntermediateField.fixingSubgroup_sup,extension,extension,
      Record.cut_fixing _ (B.cyclic_lc χ hc c),Record.cut_fixing _ (B.cyclic_lc χ hc d)]
    exact congrArg IntermediateField.fixedField (MonoidHom.ker_prod _ _).symm
  rw [he,Record.cut_degree _ ((B.cyclic_lc χ hc c).prodMk (B.cyclic_lc χ hc d)),
    MonoidHom.range_eq_top.mpr (B.two_onto χ ne),Subgroup.card_top,
    Nat.card_prod,Nat.card_congr Multiplicative.toAdd,Nat.card_zmod,sq]

end Pairs
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.Pairs.extension_degree
#print axioms ECPoints.Global.NorthBridge.Pairs.extension_cyclic
#print axioms ECPoints.Global.NorthBridge.Pairs.first_unram
#print axioms ECPoints.Global.NorthBridge.Pairs.second_unram
#print axioms ECPoints.Global.NorthBridge.Pairs.other_unram
#print axioms ECPoints.Global.NorthBridge.Pairs.extension_injective
#print axioms ECPoints.Global.NorthBridge.Pairs.composite_degree
