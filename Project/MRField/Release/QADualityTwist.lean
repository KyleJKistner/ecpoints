import MRField.Release.QADualityFaithful
import MRField.Release.QADualityCocycles

/-!
# From the actual trace action to the character twist

Use the same inverse scalar as the host cochain equation. Transport
the action via the fixed equivalence of absolute Galois groups. The
character is a unit, so the stable subspaces are independent of it.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 6600
namespace QADuality.Comparison
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open Matrix Groups MumfordTate MRScout.Abelian MRScout.Fields MRScout.Digits
open MRField Orbit QAInterp
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] {A : SAV.AbVar K}
    {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable (p a : ℕ) [hp : Fact p.Prime] (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A)
local notation "P" => A.Point (AlgebraicClosure K)
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Points p a (Geom A)
local notation "H" => LastStep p a
local notation "F" => Cyclo.L p a
local notation "O" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ζ" => Cyclo.zeta p a
local notation "ℓ" => prime p
local notation "f₀" => Adic.coord (prime p) e
local notation "ρ" => QAInterp.rep (pointAction A K) p a
local notation "B" => CategoryTheory.End (group A)
variable (hc : X.ArithmeticComparison) (φ : SAV.GK K →* Indices p a)
local notation "ι" => Cyclo.integral p a
local notation "R" => Betti.model hc p a
local notation "c" => embed p a e

omit [DecidableEq n] [Fintype n] in
theorem rotate (u : Indices p a) (x : Y) :
    c (QAInterp.scalar p a u • x) = ι (QAInterp.scalar p a u) • c x := by
  change c (Coeff.z p a ^ exponent u • x) = ι (Coeff.z p a ^ exponent u) • c x
  rw [map_pow,Cyclo.integral_z]
  induction exponent u with
  | zero => rw [pow_zero,pow_zero,one_smul,one_smul]
  | succ d ih => rw [pow_succ' (Coeff.z p a) d,pow_succ' ζ,mul_smul,mul_smul,translate,ih]

def character : SAV.GK K →* F :=
  ((ι).toMonoidHom.comp (QAInterp.scalar p a)).comp φ⁻¹

local notation "χ" => character p a φ

omit [NumberField K] in
theorem character_ne (g : SAV.GK K) : χ g ≠ 0 := by
  intro eq
  have h := map_mul (χ) g g⁻¹
  rw [mul_inv_cancel,map_one,eq,zero_mul] at h
  exact one_ne_zero h

def twisted : Representation F (SAV.GK K) (n → F) where
  toFun g := χ g • R ((absolute K).symm g)
  map_one' := by rw [map_one,map_one,map_one,one_smul]
  map_mul' g h := by
    rw [map_mul,map_mul,map_mul,smul_mul_assoc,mul_smul_comm,mul_smul]

local notation "σ" => twisted p a hc φ

theorem stable_iff (W : Submodule F (n → F)) : RepStable σ W ↔ RepStable R W := by
  constructor
  · intro h g v hv
    let t := absolute K g
    have e : χ t • R ((absolute K).symm t) v ∈ W := h t hv
    have hs := W.smul_mem ((χ t)⁻¹) e
    rw [inv_smul_smul₀ (character_ne p a φ t),ContinuousMulEquiv.symm_apply_apply] at hs
    exact hs
  · intro h g v hv
    exact W.smul_mem _ (h ((absolute K).symm g) hv)

theorem simple_twist {W : Submodule F (n → F)} (h : Constituents.Simple R W) :
    Constituents.Simple σ W where
  stable := (stable_iff p a hc φ W).mpr h.stable
  nonzero := h.nonzero
  minimal Q l st nz := h.minimal Q l ((stable_iff p a hc φ Q).mp st) nz

theorem twisted_action (read : Reads ℓ X e) (g : SAV.GK K) (x : Y) :
    c (QAInterp.scalar p a (φ g)⁻¹ • ρ g x) = σ g (c x) := by
  obtain ⟨h,rfl⟩ := (absolute K).surjective g
  rw [rotate,action p a e hc read]
  change χ (absolute K h) • R h (c x) =
    χ (absolute K h) • R ((absolute K).symm (absolute K h)) (c x)
  rw [ContinuousMulEquiv.symm_apply_apply]

theorem piece_action (read : Reads ℓ X e) (C : Piece A p a) (g : SAV.GK K) (x : C.lattice) :
    c (QAInterp.scalar p a (φ g)⁻¹ • C.representation g x).val = σ g (c x.val) :=
  twisted_action p a e hc φ read g x.val

end QADuality.Comparison
#print axioms QADuality.Comparison.rotate
#print axioms QADuality.Comparison.stable_iff
#print axioms QADuality.Comparison.simple_twist
#print axioms QADuality.Comparison.twisted_action
#print axioms QADuality.Comparison.piece_action
