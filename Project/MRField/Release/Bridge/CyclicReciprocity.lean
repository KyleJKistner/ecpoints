import MRField.Release.Bridge.CyclicTest
import MRField.Release.Bridge.ProcyclicField
import OAI.NumberTheory.Transcendence.Arith.CFT.Reciprocity
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import OAI.NumberTheory.Transcendence.Arith.CFT.Lower

/-!
# The norm subgroup for a matched cyclic character

The reciprocity theorem and both norm index bounds are specialized
from openai/math. The idèle character of a cyclic test detects exactly
the norm subgroup modulo principal idèles. At each prescribed place it
is the valuation in the usual additive Tate coordinates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open Procyclic Selmer.Primitive Topology

theorem counts : Descent.Counts :=
  Descent.Counts.assemblyStep NormBound.assemblyStep
    (@UpperNorm.assemblyStep (@Thesis.assemblyStepLTheory.{0}))

theorem reciprocity : Reciprocity :=
  @Reciprocity.assemblyStep counts CycloAux.assemblyStep

attribute [local instance] reciprocity

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {χ : GalChar K} {ψ : Hecke K}

theorem norm_kernel (m : Match χ ψ) : ψ.ker = Descent.norms χ := by
  have h : Descent.norms χ ≤ ψ.ker :=
    sup_le ψ.le_ker_diag (m.trivial_norm χ.le_H χ.GKrel_H.le)
  have bound := counts.lo K χ.H
  have : (Descent.norms χ).FiniteIndex := ⟨bound.index.1⟩
  have iu : (Descent.norms χ).index ≤ Module.finrank K χ.H :=
    counts.hi K χ.H bound.isOpen
  rw [χ.finrank_H,m.order_eq counts.lo,ψ.orderOf_eq] at iu
  exact (h.eq_or_lt.resolve_right fun lt => (Subgroup.index_strictAnti lt).not_ge iu).symm

theorem norm_witness (m : Match χ ψ) {x : Idele K} (hx : ψ x = 1) :
    ∃ a : Kˣ, ∀ (v : Place K) (w : Place χ.H) (h : w.comap (inc χ.le_H) = v),
      x v / v.algebraUnits a ∈ (Place.normMap h).range := by
  have hm : x ∈ Descent.norms χ := (norm_kernel m) ▸ (show x ∈ ψ.ker from hx)
  obtain ⟨_,⟨a,rfl⟩,u,hu,rfl⟩ := Subgroup.mem_sup.mp hm
  refine ⟨a, fun v w h => ?_⟩
  change v.algebraUnits a * u v / v.algebraUnits a ∈ _
  rw [mul_div_cancel_left]
  exact ((counts.lo K χ.H).mem u).mp hu v w h

theorem component_norm (m : Match χ ψ) {v : Place K} {w : Place χ.H}
    (h : w.comap (inc χ.le_H) = v) {x : v.Completionˣ}
    (hx : x ∈ (Place.normMap h).range) : ψ.component v x = 1 := by
  obtain ⟨a,rfl⟩ := hx
  rw [Hecke.component_apply,← Idele.normMap_single h]
  exact m.trivial_norm χ.le_H χ.GKrel_H.le ⟨_,rfl⟩

variable {p : ℕ} [NeZero p] (y : GK K →* Multiplicative (ZMod p)) (hy : LC₁ (𝓝) y)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ)

theorem degree_component (m : Match (galCharacter y hy) ψ)
    (test : y.comp (resK K ι) = localDegreeMod K ι p)
    (a : (Place.fin (finPlace K ι)).Completionˣ) :
    ψ.component (.fin (finPlace K ι)) a = tateChar p ((finPlace K ι).ord a : ℤ) := by
  have ev (g : localGal K ι) :
      galCharacter y hy (resK K ι g) = tateChar p (localDegreeMod K ι p g).toAdd := by
    rw [← test]
    rfl
  have hu : ψ.Unramified (finPlace K ι) := by
    refine (m.unramified_iff ι).mpr fun g hg => ?_
    rw [ev,localDegreeMod_inertia K ι p g hg]
    exact AddChar.map_zero_eq_one _
  obtain ⟨g,hg⟩ := exists_geoFrobAt K ι
  let t : localGal K ι := ⟨g,hg.1⟩
  have he : IsGeoFrobK K ι (resK K ι t⁻¹)⁻¹ := by
    rw [← map_inv,inv_inv,isGeoFrobK_iff]
    exact ⟨t,hg.2,rfl⟩
  have hd : localDegreeMod K ι p t⁻¹ = Multiplicative.ofAdd 1 :=
    IsGeoFrob.localDegreeMod_inv p hg.2
  rw [hu.component_eq,m.euler ι hu he,ev,hd,tateChar_intCast]
  rfl

def valuation (p : ℕ) (v : FinPlace K) :
    (Place.fin v).Completionˣ →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (v.ord x : ZMod p)) (by
    intro a b
    simp only [v.ord_mul,Int.cast_add]
    rfl)

theorem valuation_onto (v : FinPlace K) : Function.Surjective (valuation p v) := by
  intro x
  refine ⟨v.uniformizer ^ x.toAdd.val,Multiplicative.toAdd.injective ?_⟩
  change (v.ord _ : ZMod p) = x.toAdd
  rw [v.ord_pow,v.ord_uniformizer,mul_one,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem valuation_index (v : FinPlace K) : (valuation p v).ker.index = p := by
  have ht : (valuation p v).range = ⊤ := MonoidHom.range_eq_top.mpr (valuation_onto v)
  rw [Subgroup.index_ker,ht,Subgroup.card_top]
  exact Nat.card_zmod p

theorem norm_iff (m : Match (galCharacter y hy) ψ)
    (sur : Function.Surjective y) (test : y.comp (resK K ι) = localDegreeMod K ι p)
    (a : (Place.fin (finPlace K ι)).Completionˣ) :
    a ∈ (Place.normMap (FinPlace.over (comap_finPlace ι (galCharacter y hy).le_H))).range ↔
      ((finPlace K ι).ord a : ZMod p) = 0 := by
  let ξ := galCharacter y hy
  let v := finPlace K ι
  let w := finPlace ξ.H ι
  have hw : (Place.fin w).comap (algebraMap K ξ.H) = Place.fin v :=
    FinPlace.over (comap_finPlace ι ξ.le_H)
  let N := (Place.normMap hw).range
  have sub : N ≤ (valuation p v).ker := by
    intro x hx
    have e := component_norm m hw hx
    rw [degree_component y hy ι m test,← AddChar.map_zero_eq_one (tateChar p),
      (injective_tateChar p).eq_iff] at e
    exact congrArg Multiplicative.ofAdd e
  have bound : N.index = (Place.fin w).relDeg (algebraMap K ξ.H) :=
    (counts.lo K ξ.H).localIndex _ _ hw
  have : N.FiniteIndex := ⟨by rw [bound]; exact (Place.relDeg_pos _ _).ne'⟩
  have iu : N.index ≤ (valuation p v).ker.index := by
    rw [bound,valuation_index]
    refine Nat.le_of_dvd (NeZero.pos p) ?_
    exact ⟨_, (fixed_finrank y hy sur).symm.trans
      ((Place.card_above_mul_relDeg hw).symm.trans (mul_comm _ _))⟩
  have he := sub.eq_or_lt.resolve_right fun lt => (Subgroup.index_strictAnti lt).not_ge iu
  change a ∈ N ↔ _
  rw [he,MonoidHom.mem_ker]
  exact Multiplicative.ofAdd.injective.eq_iff

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.norm_iff
