import Bridge.CommonHistorySilent

/-!
# An absolute commutator word with any required old matrix change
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

variable {B : Type*} [CommGroup B] (φ : North.GQ →* B)

local notation "K₀" => extraKernel E q r η φ

theorem word_observation (w : List (K₀ × K₀)) :
    φ (Translation.word w).val = 1 :=
  extra_observation φ _

theorem word_action (w : List (K₀ × K₀)) :
    Curve.residual E p (Translation.word w).val = 1 := by
  have h := congrArg Prod.fst (MonoidHom.mem_ker.mp (Translation.word w).property)
  exact congrArg Units.val h

theorem word_signs (w : List (K₀ × K₀)) :
    ζ (Translation.word w).val = 1 :=
  congrArg Prod.fst (congrArg Prod.snd (MonoidHom.mem_ker.mp (Translation.word w).property))

/-- One word of d commutators, chosen inside a kernel fixing even the
auxiliary abelian observations, translates the value at every silent
element simultaneously. All abelian characters on this smaller kernel
also vanish on the word. -/
theorem translate (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) (H : Matrix (Fin d) (Fin d) R) (hH : Hᴴ = H) :
    ∃ w : List (K₀ × K₀), w.length = d ∧
      ∀ g : North.GQ, a.absolute.Silent g →
        let g' := (Translation.word w).val * g
        a.absolute.Silent g' ∧ a.absolute.L g' = a.absolute.L g ∧
          a.absolute.x g' = a.absolute.x g ∧ a.absolute.value g' = a.absolute.value g + H := by
  obtain ⟨w,hw,_,ht⟩ := a.absolute.value_translate (K₀).subtype
    (a.extra_trivial φ) (a.extra_sim φ) (φ.comp (K₀).subtype)
    (a.joint_values φ hi wit) (standard_pair (q := q) (r := r) (p := p))
    (half_spec odd) H hH
  exact ⟨w,by simpa using hw,ht⟩

theorem word_target (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {g : North.GQ} (hg : a.absolute.Silent g)
    (Z : Matrix (Fin d) (Fin d) R) (hz : Zᴴ = Z) :
    ∃ w : List (K₀ × K₀), w.length = d ∧
      let g' := (Translation.word w).val * g
      a.absolute.Silent g' ∧ a.absolute.x g' = a.absolute.x g ∧ a.absolute.value g' = Z := by
  have herm := a.absolute.value_hermitian a.absolute_symmetric hg
  obtain ⟨w,hw,ht⟩ := a.translate φ hi wit (Z - a.absolute.value g)
    (by rw [conjTranspose_sub, hz, herm])
  obtain ⟨hs,_,hx,hv⟩ := ht g hg
  exact ⟨w,hw,hs,hx,hv.trans (by abel)⟩

#print axioms word_target

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
