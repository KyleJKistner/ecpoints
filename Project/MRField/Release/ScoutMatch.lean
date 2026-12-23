import MRField.Release.ScoutSign

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
namespace MRScout.Sign
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.CFT
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.LocalCyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Topology Function
open Multiplicative
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p ℓ : ℕ}
  [Fact p.Prime] [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
  (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)
  (odd : 2 < p) (a : Kˣ)
local notation "F" => finPlace K ι
local notation "D" => localDegreeMod K ι p
local notation "Y" => y.comp (resK K ι)
variable {ψ : Hecke K}
attribute [local instance] ECPoints.Global.Cyclic.reciprocity

/-- At an unramified place the character is an explicit multiple of degree. -/
theorem from_match (m : Match (galCharacter y hy) ψ) (hu : ψ.Unramified F) :
    ∃ r : ZMod p, (∀ g, (Y g).toAdd = r * (D g).toAdd) ∧ ψ.euler F = tateChar p r := by
  obtain ⟨g,hg⟩ := exists_geoFrobAt K ι
  let t : localGal K ι := ⟨g,hg.1⟩
  have he : IsGeoFrobK K ι (resK K ι t⁻¹)⁻¹ := by
    rw [← map_inv,inv_inv,isGeoFrobK_iff]
    exact ⟨t,hg.2,rfl⟩
  let r := (Y t⁻¹).toAdd
  refine ⟨r,?_,m.euler ι hu he⟩
  let z : localGal K ι →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun u => ofAdd (r * (D u).toAdd)) (by
      intro u v
      rw [map_mul D u v,toAdd_mul,mul_add,ofAdd_add])
  have h1 : Continuous Y :=
    ((IsLocallyConstant.iff_eventually_eq _).mpr (local_lc ι y hy)).continuous
  have h2 : Continuous z :=
    continuous_ofAdd.comp (continuous_const.mul
      (continuous_toAdd.comp (continuous_localDegreeMod K ι p)))
  have h3 (j : localGal K ι) (hj : (j : GQp ℓ) ∈ Arith.Local.inertia ℓ) : Y j = z j := by
    have h := (m.unramified_iff ι).mp hu j hj
    rw [galCharacter_apply,← AddChar.map_zero_eq_one (tateChar p)] at h
    apply toAdd.injective
    change (y (resK K ι j)).toAdd = r * (D j).toAdd
    rw [localDegreeMod_inertia K ι p j hj,toAdd_one,mul_zero]
    exact injective_tateChar p h
  have h4 : Y t⁻¹ = z t⁻¹ := by
    change ofAdd r = ofAdd (r * (D t⁻¹).toAdd)
    have hd : D t⁻¹ = ofAdd 1 := IsGeoFrob.localDegreeMod_inv p hg.2
    rw [hd,toAdd_ofAdd,mul_one]
  rw [map_inv,map_inv,inv_inj] at h4
  have h : Y = z := localGal_hom_ext h1 h2 h3 (g := t) hg.2 h4
  intro j
  exact congrArg toAdd (DFunLike.congr_fun h j)

/-- The unramified computation agrees with the matched idèle component
for every value of the unramified character, including zero. -/
theorem away_value (m : Match (galCharacter y hy) ψ) (hu : ψ.Unramified F) :
    tateChar p (evaluate ι odd ((absoluteConditions K p).cls (Cyclic.cup y hy a))) =
      ψ.component (.fin F) ((Place.fin F).algebraUnits a) := by
  obtain ⟨r,hr,he⟩ := from_match ι y hy m hu
  rw [scaled ι y hy odd a r hr,hu.component_eq,he,mul_comm,
      ← zsmul_eq_mul,AddChar.map_zsmul_eq_zpow]

/-- The active value follows from unramified reciprocity at the other
places and the two global sum laws. There is no local sign hypothesis. -/
theorem one_mark (m : Match (galCharacter y hy) ψ) (sur : Surjective y)
    (v : FinPlace K) (unr : ∀ w, w ≠ v → ψ.Unramified w) :
    tateChar p (evaluate (pointAt v) odd ((absoluteConditions K p).cls (Cyclic.cup y hy a))) =
      ψ.component (.fin v) ((Place.fin v).algebraUnits a) := by
  let x := Idele.diag a
  let Z := (absoluteConditions K p).cls (Cyclic.cup y hy a)
  let comp (w : FinPlace K) := ψ.component (.fin w) (x (.fin w))
  let S := insert v (Function.mulSupport comp)
  have hv : v ∈ S := Set.mem_insert _ _
  have fin : S.Finite := by
    have h : (Function.mulSupport comp).Finite :=
      (ψ.component_finsupp x).preimage (show Set.InjOn (fun w : FinPlace K => Place.fin w)
        _ from fun _ _ _ _ he => Place.fin.inj he)
    exact h.insert _
  let := fin.fintype
  have out (w : FinPlace K) (hw : w ∉ S) : comp w = 1 :=
    Classical.byContradiction fun h => hw (Set.mem_insert_of_mem _ h)
  have hZ : Supported S Z := by
    intro q _ j hj
    apply (invariant j (completionConditions (K := K) (p := p) j) odd).injective
    rw [map_zero]
    change evaluate j odd Z = 0
    apply injective_tateChar p
    rw [AddChar.map_zero_eq_one]
    exact (away_value j y hy odd a m (unr _ (fun h => hj (h.symm ▸ hv)))).trans (out _ hj)
  let f (w : S) := evaluate (pointAt w.val) odd Z
  let b (w : S) := tateChar p (f w)
  let d (w : S) := comp w.val
  have hb : ∏ w, b w = 1 := by
    have h (t : Finset S) : ∏ w ∈ t, b w = tateChar p (∑ w ∈ t, f w) := by
      induction t using Finset.induction_on with
      | empty => rw [Finset.prod_empty,Finset.sum_empty,AddChar.map_zero_eq_one]
      | @insert w t hw ih =>
        rw [Finset.prod_insert hw,Finset.sum_insert hw,ih,AddChar.map_add_eq_mul]
    exact (h _).trans (by
      unfold f
      rw [absolute_sum S odd Z hZ,AddChar.map_zero_eq_one])
  have hp : orderOf ψ = p := (m.order_eq counts.lo).symm.trans (galCharacter_order y hy sur)
  have hd : ∏ w, d w = 1 :=
    (components (S := S) odd hp x out).trans (ψ.le_ker_diag ⟨a,rfl⟩)
  let v' : S := ⟨v,hv⟩
  have same : ∏ w ∈ Finset.univ.erase v', b w = ∏ w ∈ Finset.univ.erase v', d w := by
    refine Finset.prod_congr rfl ?_
    intro w hw
    have hne : w.val ≠ v := fun e => (Finset.mem_erase.mp hw).1 (Subtype.ext e)
    have e := away_value (pointAt w.val) y hy odd a m
      (by rw [finPlace_pointAt]; exact unr _ hne)
    exact e.trans (congrArg comp (finPlace_pointAt w.val))
  have nz : (∏ w ∈ Finset.univ.erase v', b w) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => tateChar_ne_zero _
  rw [← Finset.prod_erase_mul _ b (Finset.mem_univ v')] at hb
  rw [← Finset.prod_erase_mul _ d (Finset.mem_univ v'),← same] at hd
  exact mul_left_cancel₀ nz (hb.trans hd.symm)

theorem marked_cup (m : Match (galCharacter y hy) ψ) (sur : Surjective y)
    (v : FinPlace K) (unr : ∀ w, w ≠ v → ψ.Unramified w)
    (r : ZMod p) (mark : ψ.component (.fin v) ((Place.fin v).algebraUnits a) = tateChar p r)
    (w : cycles ((tateLine K p).comp (resK K (pointAt v))) (𝓝))
    (hw : ∀ g h, w.val g h =
      (y.comp (resK K (pointAt v)) g).toAdd *
      ((tateLine K p) (resK K (pointAt v) g) * (globalCycle p (pointAt v) a).val h)) :
    invariant (pointAt v) (completionConditions (K := K) (p := p) (pointAt v)) odd
      ((completionConditions (K := K) (p := p) (pointAt v)).cls w) = -r := by
  have h := injective_tateChar p ((one_mark y hy odd a m sur v unr).trans mark)
  rw [evaluate, LinearMap.comp_apply,restrict_cup,symbol_global] at h
  let H := completionConditions (K := K) (p := p) (pointAt v)
  let coord := invariant (K := K) (p := p) (pointAt v) H odd
  have he := flip (pointAt v) (y.comp (resK K (pointAt v)))
    (local_lc (pointAt v) y hy) (globalCycle p (pointAt v) a) H w hw
  exact (congrArg coord he).trans ((map_neg coord _).trans (congrArg Neg.neg h))

end MRScout.Sign
#print axioms MRScout.Sign.from_match
#print axioms MRScout.Sign.away_value
#print axioms MRScout.Sign.one_mark
#print axioms MRScout.Sign.marked_cup
