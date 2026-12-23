import MRField.Release.Bridge.CyclicHyperplane

/-!
The scalar for the active prime in §6 can be computed by the sum formula.
Only the unramified normalization is used at the other places. Characters
are written multiplicatively with additive values modulo p.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5700
set_option maxHeartbeats 1200000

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

theorem scaled (r : ZMod p) (test : ∀ g, (Y g).toAdd = r * (D g).toAdd) :
    evaluate ι odd ((absoluteConditions K p).cls (Cyclic.cup y hy a)) = r * (((F).ord ((Place.fin F).algebraUnits a)) : ZMod p) := by
  let H := completionConditions (K := K) (p := p) ι
  have hs : (symbol ι Y (local_lc ι y hy) H ((Place.fin F).algebraUnits a)).toAdd =
      r • (degreeSymbol ι H ((Place.fin F).algebraUnits a)).toAdd := by
    unfold degreeSymbol
    rw [symbol_global,symbol_global,← map_smul]
    apply congrArg H.cls
    apply Subtype.ext
    funext g h
    change (globalCycle p ι a).val g * (Y h).toAdd =
      r * ((globalCycle p ι a).val g * (D h).toAdd)
    rw [test, mul_left_comm]
  rw [evaluate, LinearMap.comp_apply,restrict_cup,hs, map_smul]
  change r • invariant ι H odd _ = _
  rw [invariant_symbol]
  rfl

/-- Verify finite support by degree and valuation only. -/
theorem supported (S : Set (FinPlace K))
    (outside : ∀ (q : ℕ) [Fact q.Prime], ∀ j : qbar →+* Qpbar q, finPlace K j ∉ S →
      ∃ r : ZMod p, (∀ g, (y.comp (resK K j) g).toAdd =
        r * (localDegreeMod K j p g).toAdd) ∧
        r * (((finPlace K j).ord ((Place.fin (finPlace K j)).algebraUnits a)) : ZMod p) = 0)
    (hp : 2 < p) : Supported S ((absoluteConditions K p).cls (Cyclic.cup y hy a)) := by
  intro q _ j hj
  obtain ⟨r,he,hv⟩ := outside q j hj
  apply (invariant j (completionConditions (K := K) (p := p) j) hp).injective
  rw [map_zero]
  exact (scaled j y hy hp a r he).trans hv

theorem at_only_ramified (S : Set (FinPlace K)) [Fintype S] (v : S)
    (support : Supported S ((absoluteConditions K p).cls (Cyclic.cup y hy a))) (value : S → ZMod p) (sum : ∑ w, value w = 0)
    (rest : ∀ w : S, w ≠ v → ∃ r : ZMod p,
      (∀ g, (y.comp (resK K (pointAt w.val)) g).toAdd =
        r * (localDegreeMod K (pointAt w.val) p g).toAdd) ∧
      value w = r * (w.val.ord ((Place.fin w.val).algebraUnits a) : ZMod p)) :
    evaluate (pointAt v.val) odd ((absoluteConditions K p).cls (Cyclic.cup y hy a)) = value v := by
  let f (w : S) := evaluate (pointAt w.val) odd ((absoluteConditions K p).cls (Cyclic.cup y hy a)) - value w
  have hz : ∑ w, f w = 0 := by
    unfold f
    rw [Finset.sum_sub_distrib, absolute_sum S odd _ support,sum,sub_zero]
  apply sub_eq_zero.mp
  change f v = 0
  rw [← hz]
  symm
  apply Finset.sum_eq_single v
  · intro w _ hw
    obtain ⟨r,hr,hv⟩ := rest w hw
    exact sub_eq_zero.mpr ((scaled (pointAt w.val) y hy odd a r hr).trans (by
      rw [hv]
      exact congrArg (fun t : FinPlace K => r * (t.ord ((Place.fin t).algebraUnits a) : ZMod p))
        (finPlace_pointAt w.val)))
  · simp

/-- Swap the two cochains, including the Tate-line action in the second cup. -/
theorem flip (d : localGal K ι →* Multiplicative (ZMod p)) (hd : LC₁ (𝓝) d)
    (z : Z (base K p ι).T)
    (H : Conditions ((tateLine K p).comp (resK K ι)) (𝓝))
    (w : cycles ((tateLine K p).comp (resK K ι)) (𝓝))
    (hw : ∀ g h, w.val g h = (d g).toAdd * ((tateLine K p) (resK K ι g) * z.val h)) :
    H.cls w = - cupClass ι d hd H z := by
  apply eq_neg_of_add_eq_zero_left
  change H.cls w + H.cls (cupCycle ι d hd z) = 0
  rw [← map_add]
  apply (H.cls_zero _).mpr
  refine ⟨fun g => -(z.val g * (d g).toAdd),?_,?_⟩
  · intro g
    filter_upwards [hd g,z.property.1.eventually_eq g] with j hj hz
    rw [hz,hj]
  funext g j
  have hm : (d (g*j)).toAdd = (d g).toAdd + (d j).toAdd := congrArg toAdd (map_mul d g j)
  have ht : z.val (g*j) = (tateLine K p) (resK K ι g) * z.val j + z.val g := by
    rw [z.property.2,line_apply]
    rfl
  change (tateLine K p) (resK K ι g) * (-(z.val j * (d j).toAdd)) -
    (-(z.val (g*j) * (d (g*j)).toAdd)) + -(z.val g * (d g).toAdd) =
    w.val g j + z.val g * (d j).toAdd
  rw [hm,ht,hw]
  ring

/-- A direct normalization for a local cocycle in the opposite order.
The finite sum hypothesis is supplied by the diagonal idèle. -/
theorem opposite_value (S : Set (FinPlace K)) [Fintype S] (v : S)
    (support : Supported S ((absoluteConditions K p).cls (Cyclic.cup y hy a)))
    (value : S → ZMod p) (sum : ∑ w, value w = 0)
    (rest : ∀ w : S, w ≠ v → ∃ r : ZMod p,
      (∀ g, (y.comp (resK K (pointAt w.val)) g).toAdd =
        r * (localDegreeMod K (pointAt w.val) p g).toAdd) ∧
      value w = r * (w.val.ord ((Place.fin w.val).algebraUnits a) : ZMod p))
    (w : cycles ((tateLine K p).comp (resK K (pointAt v.val))) (𝓝))
    (hw : ∀ g h, w.val g h =
      (y.comp (resK K (pointAt v.val)) g).toAdd *
      ((tateLine K p) (resK K (pointAt v.val) g) * (globalCycle p (pointAt v.val) a).val h)) :
    invariant (pointAt v.val) (completionConditions (K := K) (p := p) (pointAt v.val)) odd
      ((completionConditions (K := K) (p := p) (pointAt v.val)).cls w) = -value v := by
  have h := at_only_ramified y hy odd a S v support value sum rest
  rw [evaluate, LinearMap.comp_apply,restrict_cup,symbol_global] at h
  let H := completionConditions (K := K) (p := p) (pointAt v.val)
  let coord := invariant (K := K) (p := p) (pointAt v.val) H odd
  have he := flip (pointAt v.val) (y.comp (resK K (pointAt v.val)))
    (local_lc (pointAt v.val) y hy) (globalCycle p (pointAt v.val) a) H w hw
  exact (congrArg coord he).trans ((map_neg coord _).trans (congrArg Neg.neg h))

end MRScout.Sign

#print axioms MRScout.Sign.scaled
#print axioms MRScout.Sign.supported
#print axioms MRScout.Sign.at_only_ramified
#print axioms MRScout.Sign.flip

#print axioms MRScout.Sign.opposite_value
