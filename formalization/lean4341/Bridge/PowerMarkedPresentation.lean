import Bridge.PowerCanonical
import Bridge.HaarFiniteTransfer

/-!
# Presentations at every precision, for every marked character

An integral presentation on the prescribed cyclotomic action gives
simultaneously all finite-precision witnesses needed for counting.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8900

namespace ECPoints.Conductor.Primitive
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues
open ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive Selmer.KummerPreimage Selmer.Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Matrix
open Selmer.SwitchRing.Frame.Arithmetic (total total_apply)
open Filter Function Topology ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)

local notation "K" => Coef.standard p.val k
local notation "N" => p.val^(k+1)
local notation "R₀" => CycloRing p k


open HaarFinite
variable (χ : GQ →* Multiplicative (ZMod (p.val^(k+1)))) (hc : IsLocallyConstant χ)

def number : ℕ := size E p k (decode p k χ)

include hi in
theorem presentation :
    ∃ U : SkewHerm p k (number E p k χ), Realizes E p k odd χ hc U := by
  let θ : Fin 0 → Additive GQ →+ Fin (N) := 0
  obtain ⟨_,_,_,all⟩ := simultaneous E p k odd hi (decode p k χ) θ
    (decode_lc p k χ hc) (fun i => Fin.elim0 i) (fun _ _ i => Fin.elim0 i)
  obtain ⟨U,_,h⟩ := all 0
  refine ⟨U,h χ hc ?_⟩
  apply AddMonoidHom.ext
  intro g
  change total (decode p k χ) θ 0 (.ofMul g.toMul) = decode p k χ (.ofMul g.toMul)
  rw [total_apply]
  simp

variable {G : Type} [CommGroup G] [Fintype G]
  (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (φ : MarkedExt G)
local notation "twist" => family E p k odd ℓ

theorem witness {d : ℕ} {Y : SkewHerm p k d}
    (h : Realizes E p k odd (ℓ.comp φ.1) (marked_lc p k ℓ φ) Y) :
    dimension ℓ (twist) φ = d ∧
      ∀ (m : ℕ) (C : Codes p k d m), Presents ℓ (twist) C φ (C.encode Y) := by
  let tw := (twist) φ
  let X := tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val
  let : Module (R₀) X := tw.dualMod
  obtain ⟨e⟩ := (show Nonempty (skewCoker Y ≃ₗ[R₀] X) from h)
  refine ⟨residual_presentation p k d Y e,fun m C => ?_⟩
  let I : Ideal (R₀) := Ideal.span {piPow p k m}
  let f := Submodule.Quotient.equiv (I • (⊤ : Submodule (R₀) X))
    (I • (⊤ : Submodule (R₀) (skewCoker Y))) e.symm (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])
  change Nonempty (modPiPow p k m X ≃ₗ[R₀] reducedCoker (C.matrix (C.encode Y)))
  rw [C.correct]
  exact ⟨f.trans (skewCokerModEquiv m Y)⟩

include hi in
theorem dimension_eq :
    dimension ℓ (twist) φ = number E p k (ℓ.comp φ.1) := by
  obtain ⟨_,h⟩ := presentation E p k odd hi _ (marked_lc p k ℓ φ)
  exact (witness E p k odd ℓ φ h).1

include hi in
theorem all_codes {d : ℕ} (hd : dimension ℓ (twist) φ = d) :
    ∃ Y : SkewHerm p k d,
      ∀ (m : ℕ) (C : Codes p k d m), Presents ℓ (twist) C φ (C.encode Y) := by
  obtain ⟨Y,h⟩ := presentation E p k odd hi _ (marked_lc p k ℓ φ)
  obtain ⟨eq,w⟩ := witness E p k odd ℓ φ h
  rw [← hd,eq]
  exact ⟨Y,w⟩

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.presentation
#print axioms ECPoints.Conductor.Primitive.dimension_eq
#print axioms ECPoints.Conductor.Primitive.all_codes
