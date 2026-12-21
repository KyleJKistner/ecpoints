import Bridge.CommonHistoryFibre
import Bridge.CommonHistoryTrial

/-!
# The actual weighted target and a candidate in every radical fibre
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

attribute [local instance] arrayStar ReadRing.finite ReadRing.module_finite

variable {p : Nat.Primes} {k j l d : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val)


namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


local notation "R" => OldRing p r q
local notation "T" => Subtype (· ∈ earlier r q)
local notation "ζ" => priorSigns q r η
local notation "J" => jointSubgroup E q r η
local notation "σ₀" => priorResidue q r p
open Selmer.Frobenius Selmer.Coprime
open Selmer.SwitchRing.Frame (form)

open ECPoints.Curve.Record
variable {n : ℕ}
local notation "M₀" => level p n
local notation "C₀" => BaseGal p n
local notation "K₀" => extraKernel E q r η (level p n)

theorem target_hermitian {V : ResidualMatrix p d} (hV : Shape j V) :
    (priorTarget q V r)ᴴ = priorTarget q V r :=
  oldArrayTest_hermitian (Function.Embedding.refl _) q V
    (fun _ => (0 : Additive North.GQ →+ Fin (p.val ^ (0+1)))) r hV

/-- Here x and y are the signed mod-p inertia values of the *change*
at the left and right primes. In particular one must negate x when
starting from the positive mark of the left factor. -/
def goal (v : Nat.Primes) (x y : ZMod p.val) (V : ResidualMatrix p d) :=
  algebraMap (ZMod p) R (-y)⁻¹ •
    ((priorTarget q V r)ᵀ + algebraMap (ZMod p) R x • a.absolute.value (Frob v))

theorem goal_hermitian {v : Nat.Primes} (hv : Quiet E p v) (sv : p.val ∣ v.val-1)
    (x y : ZMod p.val) {V : ResidualMatrix p d} (hV : Shape j V) :
    (a.goal v x y V)ᴴ = a.goal v x y V := by
  have he := a.absolute.value_hermitian a.absolute_symmetric (a.quiet hv sv)
  unfold goal
  rw [conjTranspose_smul, Prime.Excision.star_scalar, conjTranspose_add, conjTranspose_smul,
    Prime.Excision.star_scalar, he, conjTranspose_transpose_eq_transpose_conjTranspose, target_hermitian hV]

theorem goal_spec (v : Nat.Primes) (x y : ZMod p.val) (hy : y ≠ 0) (V : ResidualMatrix p d) :
    (algebraMap (ZMod p) R (-y) • a.goal v x y V -
      algebraMap (ZMod p) R x • a.absolute.value (Frob v))ᵀ = priorTarget q V r := by
  rw [goal, smul_smul, ← map_mul, mul_inv_cancel₀ (neg_ne_zero.mpr hy),
    map_one, one_smul, add_sub_cancel_right, transpose_transpose]

open ECPoints.PowerLocal.Replacement (silent_labels)

/-- Even if the desired radical labels are unrelated to the left prime,
there is a silent element attaining those labels and the weighted target. -/
theorem candidate_labels (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {v : Nat.Primes} (hv : Quiet E p v) (sv : p.val ∣ v.val-1)
    (x y : ZMod p.val) {V : ResidualMatrix p d} (hV : Shape j V)
    {t : ℕ} (ht : t ≤ n+1) (B : Finset Nat.Primes) (z : Kummer.Labels B (p.val ^ t)) :
    ∃ h : C₀, Curve.Silent E p h.val ∧ Kummer.labels p n t ht B h = z ∧
      a.absolute.value h.val = a.goal v x y V := by
  obtain ⟨g,hz,hg⟩ := silent_labels E p n odd hi t ht B z
  obtain ⟨h,hs,_,_,_,he,hb⟩ := a.candidate hi wit hg _ (a.goal_hermitian hv sv x y hV)
  exact ⟨h,hs,(hb _).trans hz,he⟩

#print axioms candidate_labels
#print axioms goal_spec

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
