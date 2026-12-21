import Bridge.CommonHistoryLevel
import Bridge.HaarFiniteRealizedMask

/-!
# A single integral family in the basis chosen before replacement

A version of HaarFiniteRealizedMask with arbitrary fixed coordinates on
the original absolute cohomology, and auxiliary marks on the full support.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 9300

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve ECPoints.Global
open ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive Selmer.KummerPreimage Selmer.Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic Matrix
open Filter Function Topology ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k d m l : ℕ} {G : Type} [CommGroup G] [Fintype G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (odd : 3 ≤ p.val)
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))

section Witness

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "K" => Coef.standard p.val k
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)

structure FramedFamily (base : MarkedExt G) (φ : (I → Bool) → MarkedExt G)
    (δ : I → ProfileChar p k) (d : ℕ)
    (frame : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k (ℓ.comp base.1)))) where
  source : SwitchSource E (ℓ.comp base.1) δ
  aux : source.Auxiliary
  Δ : SwitchMatrix p k d I
  skew : Δᴴ = -Δ
  minimal : Δ.map (Selmer.SwitchRing.residue (Γ) (K).C.ρ) = 0
  realized : HasFiniteWitness (fun n A => source.basedRealization odd frame n A ∧
    A.map (Frame.ρ (K).C (Nat.succ_pos n) I) = 0) Δ
  Y : (I → Bool) → SkewHerm p k d
  specialize_eq : ∀ b, (Y b).1 = Δ.map (specialize (K).C.root (bitExponents p k b))
  dim : ∀ b, dimension ℓ (family E p k odd ℓ) (φ b) = d
  presents : ∀ b m (C : Codes p k d m),
    Presents ℓ (family E p k odd ℓ) C (φ b) (C.encode (Y b))

theorem framed_switches (hi : (Curve.residual E p).IsIrreducible)
    (base : MarkedExt G) (φ : (I → Bool) → MarkedExt G) (δ : I → ProfileChar p k)
    (ht : ∀ i, IsLocallyConstant (δ i)) (h : LocalSwitches E (ℓ.comp base.1) δ)
    (he : ∀ b, ℓ.comp (φ b).1 = ℓ.comp base.1 * ∏ i, δ i ^ (b i).toNat)
    (frame : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k (ℓ.comp base.1)))) :
    Nonempty (FramedFamily E odd ℓ base φ δ d frame) := by
  obtain ⟨S,aux⟩ := source_with_aux E (ℓ.comp base.1) δ odd hi ((MarkedData.lc base).comp ℓ) ht h
  have all (n : ℕ) : ∃ A : FiniteSwitchMatrix p k d (n+1) I,
      (S.basedRealization odd frame n A ∧ A.map (Frame.ρ (K).C (Nat.succ_pos n) I) = 0) ∧
      FinitePresent E (total (decode p k (ℓ.comp base.1)) (fun i => decode p k (δ i))) n A := by
    obtain ⟨A,hA,hF⟩ := S.framed_level odd frame n
    rw [S.pulled] at hF
    exact ⟨A,⟨hA,hF.2.1⟩,hF⟩
  obtain ⟨Δ, hw, sk, red, hy⟩ := integral_with_witness E _ odd _ all
  have hall (b : I → Bool) :
      ∃ Y : SkewHerm p k d,
        Y.1 = Δ.map (specialize (K).C.root (bitExponents p k b)) ∧
        dimension ℓ (family E p k odd ℓ) (φ b) = d ∧
        ∀ m (C : Codes p k d m), Presents ℓ (family E p k odd ℓ) C (φ b) (C.encode Y) := by
    obtain ⟨Y, hY, hr⟩ := hy (bitExponents p k b)
    have hf := (decode_bits (ℓ.comp base.1) δ b).trans (congrArg (decode p k) (he b).symm)
    have hz := hr (ℓ.comp (φ b).1) ((MarkedData.lc (φ b)).comp ℓ) hf
    exact ⟨Y, hY, ECPoints.Conductor.Primitive.witness E p k odd ℓ (φ b) hz⟩
  choose Y hY hdim hpres using hall
  exact ⟨⟨S, aux, Δ, sk, red, hw, Y, hY, hdim, hpres⟩⟩

namespace FramedFamily

variable {E odd ℓ} {base : MarkedExt G} {φ : (I → Bool) → MarkedExt G}
    {δ : I → ProfileChar p k}
    {frame : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k (ℓ.comp base.1)))}
    (W : FramedFamily E odd ℓ base φ δ d frame)

def code (m : ℕ) (b : I → Bool) : SkewHermMod p k d m := skewHermQuot p k d m (W.Y b)

theorem code_presents (m : ℕ) (b : I → Bool) :
    Presents ℓ (family E p k odd ℓ) (quotientCodes p k d m) (φ b) (W.code m b) :=
  W.presents b m (quotientCodes p k d m)


end FramedFamily
end Witness

end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.framed_switches
#print axioms ECPoints.Conductor.HaarFinite.FramedFamily.code_presents
