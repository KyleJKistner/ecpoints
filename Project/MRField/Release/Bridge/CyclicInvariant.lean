import MRField.Release.Bridge.LocalCyclicQuotient
import MRField.Release.Bridge.CyclicProduct

/-!
# A canonical scalar invariant at each finite place

Normalize by the cup of a local Kummer class with unramified degree.
A cyclic character of the number field prescribing just this place
identifies the kernel with the units of valuation divisible by p.
The resulting coordinate is unique, independently of the global test.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open Procyclic LocalCyclic Selmer.Primitive Selmer.ScalarRealization Topology Function

attribute [local instance] reciprocity

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {p : ℕ} [Fact p.Prime]

open QuotientGroup

private def compareSurjections {M V : Type} [CommGroup M] [AddCommGroup V]
    [Module (ZMod p) V] (f : M →* Multiplicative V) (g : M →* Multiplicative (ZMod p))
    (hf : Surjective f) (hg : Surjective g) (he : f.ker = g.ker) : V ≃ₗ[ZMod p] ZMod p :=
  let e := (quotientKerEquivOfSurjective f hf).symm.trans
    ((quotientMulEquivOfEq he).trans (quotientKerEquivOfSurjective g hg))
  let h : V →+ ZMod p := {
    toFun := fun v => (e (Multiplicative.ofAdd v)).toAdd
    map_zero' := congrArg Multiplicative.toAdd (map_one e)
    map_add' := fun v w => congrArg Multiplicative.toAdd
      (map_mul e (Multiplicative.ofAdd v) (Multiplicative.ofAdd w)) }
  LinearEquiv.ofBijective (h.toZModLinearMap p) (Multiplicative.toAdd.bijective.comp
    (e.bijective.comp Multiplicative.ofAdd.bijective))

private theorem compareSurjections_apply {M V : Type} [CommGroup M] [AddCommGroup V]
    [Module (ZMod p) V] (f : M →* Multiplicative V) (g : M →* Multiplicative (ZMod p))
    (hf : Surjective f) (hg : Surjective g) (he : f.ker = g.ker) (a : M) :
    compareSurjections f g hf hg he (f a).toAdd = (g a).toAdd := by
  let e := quotientKerEquivOfSurjective f hf
  have h : e.symm (f a) = (a : M ⧸ f.ker) := e.symm_apply_apply (a : M ⧸ f.ker)
  change ((quotientKerEquivOfSurjective g hg) ((quotientMulEquivOfEq he)
    (e.symm (f a)))).toAdd = _
  rw [h,quotientMulEquivOfEq_mk]
  rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)
  (H : Conditions ((tateLine K p).comp (resK K ι)) (𝓝))

local notation "D" => localDegreeMod K ι p
local notation "v" => finPlace K ι

theorem degree_lc : LC₁ (𝓝) (D) :=
  (IsLocallyConstant.iff_eventually_eq _).mp
    ((IsLocallyConstant.iff_continuous _).mpr (continuous_localDegreeMod K ι p))

theorem degree_ne : (D) ≠ 1 := by
  intro h
  obtain ⟨g,hg⟩ := localDegreeMod_surjective K ι p (Multiplicative.ofAdd 1)
  rw [h] at hg
  exact (zero_ne_one : (0 : ZMod p) ≠ 1) (congrArg (@Multiplicative.toAdd (ZMod p)) hg)

def degreeSymbol := symbol ι (D) (degree_lc ι) H

theorem degreeSymbol_surjective : Surjective (degreeSymbol ι H) :=
  symbol_surjective ι (D) (degree_lc ι) H (degree_ne ι)

theorem degreeSymbol_eq {d : localGal K ι →* Multiplicative (ZMod p)}
    (hd : LC₁ (𝓝) d) (h : d = (D)) : symbol ι d hd H = degreeSymbol ι H := by
  subst d
  rfl

theorem degreeSymbol_kernel (odd : 2 < p) :
    (degreeSymbol ι H).ker = (valuation p (v)).ker := by
  obtain ⟨y,hy,sur,test⟩ := DegreeTest.exists_test odd (Set.finite_singleton (v))
  have e := test _ ι (Set.mem_singleton _)
  let ξ := galCharacter y hy
  have h := symbol_ker ι y hy ξ.le_H (fixed_kernel y hy) H
  rw [degreeSymbol_eq ι H (local_lc ι y hy) e] at h
  rw [h]
  ext a
  rw [norm_iff y hy ι ξ.match_hecke sur e,MonoidHom.mem_ker]
  exact Multiplicative.ofAdd.injective.eq_iff.symm

def invariant (odd : 2 < p) : H.H2 ≃ₗ[ZMod p] ZMod p :=
  compareSurjections (degreeSymbol ι H) (valuation p (v)) (degreeSymbol_surjective ι H)
    (valuation_onto (v)) (degreeSymbol_kernel ι H odd)

theorem invariant_symbol (odd : 2 < p) (a : (Place.fin (v)).Completionˣ) :
    invariant ι H odd (degreeSymbol ι H a).toAdd = ((v).ord a : ZMod p) :=
  compareSurjections_apply (degreeSymbol ι H) (valuation p (v)) (degreeSymbol_surjective ι H)
    (valuation_onto (v)) (degreeSymbol_kernel ι H odd) a

theorem invariant_unique (odd : 2 < p) (u : H.H2 → ZMod p)
    (h : ∀ a, u (degreeSymbol ι H a).toAdd = ((v).ord a : ZMod p)) :
    u = invariant ι H odd := by
  funext x
  obtain ⟨a,ha⟩ := degreeSymbol_surjective ι H (Multiplicative.ofAdd x)
  have hx := (h a).trans (invariant_symbol ι H odd a).symm
  rw [ha] at hx
  exact hx

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.invariant_symbol
