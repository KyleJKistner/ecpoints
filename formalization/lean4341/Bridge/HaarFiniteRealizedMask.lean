import Bridge.HaarFiniteRealizedSource
import Bridge.HaarFiniteMask

/-!
# The all-mask presentation with its finite geometric realization

A witnessed family carries the actual support and finite trace realization
as well as the integral presentation. At any desired depth a single finite
matrix supplies the residue coefficients used by all the one-pair tests.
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

structure WitnessedFamily (base : MarkedExt G) (φ : (I → Bool) → MarkedExt G)
    (δ : I → ProfileChar p k) (d : ℕ) where
  source : SwitchSource E (ℓ.comp base.1) δ
  Δ : SwitchMatrix p k d I
  skew : Δᴴ = -Δ
  minimal : Δ.map (Selmer.SwitchRing.residue (Γ) (K).C.ρ) = 0
  realized : HasFiniteWitness (source.realizes odd) Δ
  Y : (I → Bool) → SkewHerm p k d
  specialize_eq : ∀ b, (Y b).1 = Δ.map (specialize (K).C.root (bitExponents p k b))
  dim : ∀ b, dimension ℓ (family E p k odd ℓ) (φ b) = d
  presents : ∀ b m (C : Codes p k d m),
    Presents ℓ (family E p k odd ℓ) C (φ b) (C.encode (Y b))

theorem witnessed_switches (hi : (Curve.residual E p).IsIrreducible)
    (base : MarkedExt G) (φ : (I → Bool) → MarkedExt G) (δ : I → ProfileChar p k)
    (ht : ∀ i, IsLocallyConstant (δ i)) (h : LocalSwitches E (ℓ.comp base.1) δ)
    (he : ∀ b, ℓ.comp (φ b).1 = ℓ.comp base.1 * ∏ i, δ i ^ (b i).toNat)
    (hd : dimension ℓ (family E p k odd ℓ) base = d) :
    Nonempty (WitnessedFamily E odd ℓ base φ δ d) := by
  obtain ⟨S⟩ := source_exists E (ℓ.comp base.1) δ odd hi ((MarkedData.lc base).comp ℓ) ht h
  have hs : S.size = d := (S.size_eq odd).trans
    ((ECPoints.Conductor.Primitive.dimension_eq E p k odd hi ℓ base).symm.trans hd)
  obtain ⟨Δ, hw, sk, red, hy⟩ := integral_with_witness E _ odd
    (S.realizes odd) (S.at_level odd hs)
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
  exact ⟨⟨S, Δ, sk, red, hw, Y, hY, hdim, hpres⟩⟩

namespace WitnessedFamily

variable {E odd ℓ} {base : MarkedExt G} {φ : (I → Bool) → MarkedExt G}
    {δ : I → ProfileChar p k} (W : WitnessedFamily E odd ℓ base φ δ d)

def code (m : ℕ) (b : I → Bool) : SkewHermMod p k d m := skewHermQuot p k d m (W.Y b)

theorem code_presents (m : ℕ) (b : I → Bool) :
    Presents ℓ (family E p k odd ℓ) (quotientCodes p k d m) (φ b) (W.code m b) :=
  W.presents b m (quotientCodes p k d m)

/-- Choose one genuine finite source before any targets. All of the
arithmetic tests at all precisions refer to this same matrix. -/
theorem finite_for_arrays (depth : ℕ) :
    ∃ n ≥ depth, ∃ A : FiniteSwitchMatrix p k d (n + 1) I,
      W.source.realizes odd n A ∧ SameResidues W.Δ ((K).C.residue (Nat.succ_pos n)) A ∧
      ∀ m l, JetTargets m l ((K).C.residue (Nat.succ_pos n)) A →
        ∀ w : Target d m, RealizesShape w.below l (W.code m) (w.matrix p) := by
  obtain ⟨n, hn, A, hA, hs⟩ := W.realized depth
  refine ⟨n, hn, A, hA, hs, fun m l hj => ?_⟩
  exact (elementaryArrays_iff_targets _ _).mp
    ((hj.read hs W.minimal).arrays W.Y W.specialize_eq)

end WitnessedFamily
end Witness

namespace ProfileFactors

open Selmer.Boxes

variable {E odd ℓ}
    {D J : Type} {I : D → Type} {X L : (a : D) → I a → Type}
    [∀ a, Fintype (I a)] [Fintype J] [DecidableEq J]
    {v : ∀ a i, X a i → L a i} {mark : Draw X → MarkedExt G}
    (F : ProfileFactors E ℓ v mark)
    (s : (J → Bool) → ∀ a, (∀ i, L a i) → I a → Bool)
    (z : Pair v) (u : J ↪ I z.1)
    (hs : ∀ b, s b z.1 z.2.1 = extendBits u b)

include hs in
theorem witnessed_mask (hi : (Curve.residual E p).IsIrreducible)
    (hd : dimension ℓ (family E p k odd ℓ) (mark (left v z)) = d) :
    Nonempty (WitnessedFamily E odd ℓ (mark (left v z))
      (fun b => mark (choose v (s b) z))
      (fun j => F.variation z.1 (left v z).2 (right v z).2 (u j)) d) := by
  let δ := F.variation z.1 (left v z).2 (right v z).2
  have h := F.paired_localSwitches z
  have h' : LocalSwitches E (ℓ.comp (mark (left v z)).1) (fun j => δ (u j)) :=
    ⟨fun j => h.quiet (u j), fun j => h.fixed (u j)⟩
  exact witnessed_switches E odd ℓ hi (mark (left v z)) _ _
    (fun j => F.variation_lc _ _ _ (u j)) h' (F.mask_eq s z u hs) hd

end ProfileFactors
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.witnessed_switches
#print axioms ECPoints.Conductor.HaarFinite.WitnessedFamily.finite_for_arrays
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.witnessed_mask
