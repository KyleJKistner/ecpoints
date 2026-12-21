import Bridge.HaarFiniteRealizedMask
import Bridge.HaarFiniteNormalization
import Bridge.HaarFinitePrepared

/-!
# One-pair tests on the original counted boxes

Each retained active history has a model and one finite witness before
the bits are drawn. The only tests on the witness are the one-pair
matrix identities. Inactive histories and failed searches do not have
to supply a model or an embedding of trial slots.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 385000
set_option maxRecDepth 8300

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
  (z : Pair v)
local notation "K" => Coef.standard p.val k

structure PairModel (odd : 3 ≤ p.val) (d : ℕ) where
  slots : J ↪ I z.1
  mask_eq : ∀ b, s b z.1 z.2.1 = extendBits slots b
  family : WitnessedFamily E odd ℓ (mark (left v z)) (fun b => mark (choose v (s b) z))
    (fun j => F.variation z.1 (left v z).2 (right v z).2 (slots j)) d
  n : ℕ
  A : FiniteSwitchMatrix p k d (n + 1) J
  realized : family.source.realizes odd n A
  same : SameResidues family.Δ ((K).C.residue (Nat.succ_pos n)) A

theorem pair_model (hi : (Curve.residual E p).IsIrreducible)
    (hd : dimension ℓ (family E p k odd ℓ) (mark (left v z)) = d)
    (u : J ↪ I z.1) (hs : ∀ b, s b z.1 z.2.1 = extendBits u b) (depth : ℕ) :
    ∃ W : PairModel F s z odd d, depth ≤ W.n ∧ W.slots = u := by
  obtain ⟨Y⟩ := F.witnessed_mask s z u hs hi hd
  obtain ⟨n, hn, A, hA, hsame⟩ := Y.realized depth
  exact ⟨⟨u, hs, Y, n, A, hA, hsame⟩, hn, rfl⟩

variable {F s z}

def PairModel.Tests (W : PairModel F s z odd d) (m l : ℕ) : Prop :=
  JetTargets m l ((K).C.residue (Nat.succ_pos W.n)) W.A

theorem PairModel.realizes {W : PairModel F s z odd d} (h : W.Tests m l) :
    ∀ w : Target d m, RealizesShape w.below l (W.family.code m) (w.matrix p) :=
  (elementaryArrays_iff_targets _ _).mp
    (((show JetTargets m l _ W.A from h).read W.same W.family.minimal).arrays
      W.family.Y W.family.specialize_eq)

variable (F s z)

include F in
omit [Fintype J] [DecidableEq J] in
theorem mask_dimension (hi : (Curve.residual E p).IsIrreducible) (b : J → Bool) :
    dimension ℓ (family E p k odd ℓ) (mark (choose v (s b) z)) =
      dimension ℓ (family E p k odd ℓ) (mark (left v z)) := by
  obtain ⟨_, _, _, all⟩ := F.present_pair (odd := odd) hi z rfl
  exact (all (s b z.1 z.2.1)).choose_spec.2.1

variable [Fintype D] [∀ a, DecidableEq (I a)] [∀ a i, Fintype (X a i)]
    [∀ a i, DecidableEq (L a i)] [∀ a i, Fintype (L a i)]
    {Y : ℝ} (hmem : ∀ x, mark x ∈ MarkedSpace G Y)
    (hinj : Function.Injective mark) (Z : ℕ)
    (hpos : 0 < Nat.card (MarkedSpace G Y)) (hZ : Nat.card (MarkedSpace G Y) ≤ Z)

/-- All denominators, profiles and marked presentations are the original
ones. The model can be selected solely on active histories that survived. -/
theorem prepared_of_models (hi : (Curve.residual E p).IsIrreducible)
    (active good : Pair v → Prop)
    (hactive : ∀ z, good z →
      (dimension ℓ (family E p k odd ℓ) (mark (left v z)) = d ↔ active z))
    (models : ∀ z, good z → active z → PairModel F s z odd d)
    (tests : ∀ z hz ha, (models z hz ha).Tests m l) :
    Prepared ℓ (family E p k odd ℓ) d m l
      (PreBits.ofCountedBoxes v s mark hmem hinj Z hpos hZ) active good := by
  constructor
  · intro z hz b
    exact (congrArg (· = d) (F.mask_dimension (odd := odd) s z hi b)).to_iff.trans
      (hactive z hz)
  · intro z hz ha
    let W := models z hz ha
    refine ⟨_, W.family.code m, fun b => F.choose_profile (s b) z, ?_, ?_⟩
    · exact W.family.code_presents m
    · exact PairModel.realizes (tests z hz ha)

end ECPoints.Conductor.HaarFinite.ProfileFactors

#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.pair_model
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.mask_dimension
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.prepared_of_models
