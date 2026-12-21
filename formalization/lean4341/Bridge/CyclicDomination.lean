import Bridge.CyclicFirstBound
import Bridge.HaarFiniteCanonical
import Bridge.ResidualTwist

/-!
# Bounding the cyclic moments by the residual Selmer dimension

The same marked sample supplies the residual dimension and the rank
increment. This implication needs no distribution comparison.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8400

namespace ECPoints.CyclicRank
open OAI.NumberTheory.RankCircuits.XL North
open Filter Topology Function ECPoints.Statement ECPoints.Curve
open Global Global.RelativeVariety Global.RelativeVariety.Residues
open Conductor Conductor.HaarFinite
open scoped Classical Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (odd : 3 ≤ p.val)

local notation "G" => Multiplicative (ZMod p.val)

def firstMap : (G) ≃* Multiplicative (ZMod (p.val^(0+1))) :=
  AddEquiv.toMultiplicative (ZMod.ringEquivCongr (pow_one p.val).symm).toAddEquiv

variable (φ : MarkedExt (Multiplicative (ZMod p.val)))
local notation "ℓ" => MulEquiv.toMonoidHom (firstMap p)
local notation "χ" => MonoidHom.comp (ℓ) φ.val
local notation "A" => decode p 0 (χ)

theorem first_surjective : Surjective (A) := by
  intro i
  obtain ⟨g,h⟩ := ((firstMap p).surjective.comp φ.property.2)
    (Multiplicative.ofAdd (coord p 0 i))
  refine ⟨Additive.ofMul g,?_⟩
  change (coord p 0).symm (((firstMap p) (φ.val g)).toAdd) = i
  rw [show firstMap p (φ.val g) = _ from h]
  exact (coord p 0).symm_apply_apply _

theorem first_kernel (g : GQ) :
    g ∈ (fixedField φ).fixingSubgroup ↔ (A) (.ofMul g) = 0 := by
  have h₁ : g ∈ (fixedField φ).fixingSubgroup ↔ φ.val g = 1 := by
    change g ∈ (Record.cut φ.val).fixingSubgroup ↔ _
    rw [Record.cut_fixing _ (CyclicRank.marked_lc φ),MonoidHom.mem_ker]
  rw [h₁]
  change φ.val g = 1 ↔ (coord p 0).symm ((firstMap p (φ.val g)).toAdd) = 0
  rw [map_eq_zero_iff _ (coord p 0).symm.injective]
  change φ.val g = 1 ↔ firstMap p (φ.val g) = 1
  exact (map_eq_one_iff _ (firstMap p).injective).symm

def firstDim : ℕ :=
  let tw := family E p 0 odd (ℓ) φ
  letI := tw.dualMod
  residualDim p 0 (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)

theorem first_rank :
    Module.finrank ℤ ((variety E).Point (fixedField φ)) ≤
      Module.finrank ℤ ((variety E).Point ℚ) + (p.val - 1) * firstDim E p odd φ := by
  let D := modelAll E p 0 (A) (decode_lc p 0 (χ)
    (Global.RelativeVariety.marked_lc p 0 (ℓ) φ))
  let K := Coef.standard p.val 0
  let X := D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val
  let : Module K.A X := D.dualModule K odd
  let : Module (ZMod p.val) (X ⧸ Adic.tangent K.C X) :=
    AddCommGroup.zmodModule (fun q => by
      induction q using Submodule.Quotient.induction_on with
      | _ x =>
        change Submodule.Quotient.mk (p.val • x) = 0
        rw [Submodule.Quotient.mk_eq_zero,← Nat.cast_smul_eq_nsmul K.A]
        exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) Submodule.mem_top)
  exact rank_first E p (A) D (fixedField φ) (first_kernel p φ) (first_surjective p φ) K

def ResidualMoments : Prop :=
  ∀ v : ℝ, 0 < v → ∃ M : ℝ, ∀ᶠ X : ℝ in atTop,
    uniformExpect (MarkedSpace (Multiplicative (ZMod p.val)) X)
      (fun ψ => Real.exp (v * (firstDim E p odd ψ : ℝ))) ≤ M

theorem cyclic_bound (h : ResidualMoments E p odd) : CyclicBound E p := by
  let r := ((p.val - 1 : ℕ) : ℝ)
  have hr : 0 < r := by
    have hle := Nat.sub_pos_of_lt p.property.one_lt
    exact Nat.cast_pos.mpr hle
  refine ⟨fun ψ => r * firstDim E p odd ψ,fun ψ => ?_,fun v hv => ?_⟩
  · rw [sub_le_iff_le_add',show r = ((p.val-1 : ℕ) : ℝ) from rfl]
    have le := (Nat.cast_le (α := ℝ)).mpr (first_rank E p odd ψ)
    rw [Nat.cast_add,Nat.cast_mul] at le
    exact le
  · simpa only [mul_assoc] using h (v * r) (mul_pos hv hr)

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.first_rank
#print axioms ECPoints.CyclicRank.cyclic_bound
