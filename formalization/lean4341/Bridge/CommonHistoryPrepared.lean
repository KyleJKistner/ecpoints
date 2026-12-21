import Bridge.CommonHistoryTrials
import Bridge.CommonHistoryOriginal
import Bridge.HaarFiniteRealizedPrepared

/-!
# From genuine prime-pair trials to the prepared counted-box interface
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

namespace FramedFamily

variable {E odd ℓ} {base : MarkedExt G} {φ : (I → Bool) → MarkedExt G}
    {δ : I → ProfileChar p k}
    {frame : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k (ℓ.comp base.1)))}
    (W : FramedFamily E odd ℓ base φ δ d frame)


theorem shapes (trials : PrimeTrials δ odd frame m l) :
    ∀ w : Target d m, RealizesShape w.below l (W.code m) (w.matrix p) := by
  obtain ⟨n,_,A,⟨⟨Y⟩,hA⟩,hs⟩ := W.realized 0
  have test := trials.jets W.source W.aux (K) (Nat.succ_pos n) Y hA
  exact (elementaryArrays_iff_targets _ _).mp
    ((test.read hs W.minimal).arrays W.Y W.specialize_eq)

end FramedFamily
end Witness
end ECPoints.Conductor.HaarFinite

namespace ECPoints.Conductor.HaarFinite.ProfileFactors

open ECPoints.Statement ECPoints.Global.RelativeVariety
open Selmer Selmer.Boxes
open scoped Classical

variable {p : Nat.Primes} {k d m l : ℕ} {G : Type} [CommGroup G] [Fintype G]
  {E : WeierstrassCurve ℚ} [E.IsElliptic] {odd : 3 ≤ p.val}
  {ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))}
  {D J : Type} {I : D → Type} {X L : (a : D) → I a → Type}
  [∀ a, Fintype (I a)] [Fintype J] [DecidableEq J]
  {v : ∀ a i, X a i → L a i} {mark : Draw X → MarkedExt G}
  (F : ProfileFactors E ℓ v mark)
  (s : (J → Bool) → ∀ a, (∀ i, L a i) → I a → Bool)

variable [Fintype D] [∀ a, DecidableEq (I a)] [∀ a i, Fintype (X a i)]
    [∀ a i, DecidableEq (L a i)] [∀ a i, Fintype (L a i)]
    {Y : ℝ} (hmem : ∀ x, mark x ∈ MarkedSpace G Y)
    (hinj : Function.Injective mark) (Z : ℕ)
    (hpos : 0 < Nat.card (MarkedSpace G Y)) (hZ : Nat.card (MarkedSpace G Y) ≤ Z)


/-- A prior arithmetic test suffices at each selected position of each
array. No additional matrix, old-column, marking or diagram input occurs. -/
theorem prepared_of_trials (hi : (Curve.residual E p).IsIrreducible)
    (active good : Pair v → Prop)
    (hactive : ∀ z, good z →
      (dimension ℓ (family E p k odd ℓ) (mark (left v z)) = d ↔ active z))
    (tests : ∀ z (hz : good z) (ha : active z), ∃ u : J ↪ I z.1,
      (∀ b, s b z.1 z.2.1 = extendBits u b) ∧
      PrimeTrials (fun j => F.variation z.1 (left v z).2 (right v z).2 (u j)) odd
        (originalBasis E odd ℓ hi (mark (left v z)) ((hactive z hz).mpr ha)) m l) :
    Prepared ℓ (family E p k odd ℓ) d m l
      (PreBits.ofCountedBoxes v s mark hmem hinj Z hpos hZ) active good := by
  constructor
  · intro z hz b
    exact (congrArg (· = d) (F.mask_dimension (odd := odd) s z hi b)).to_iff.trans
      (hactive z hz)
  · intro z hz ha
    obtain ⟨u,hu,h⟩ := tests z hz ha
    obtain ⟨W⟩ := F.framed_mask (odd := odd) s z u hu hi ((hactive z hz).mpr ha)
    exact ⟨_, W.code m, fun b => F.choose_profile (s b) z,
      W.code_presents m, W.shapes h⟩

end ECPoints.Conductor.HaarFinite.ProfileFactors

#print axioms ECPoints.Conductor.HaarFinite.FramedFamily.shapes
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.prepared_of_trials
