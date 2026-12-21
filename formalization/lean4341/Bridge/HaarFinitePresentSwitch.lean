import Bridge.HaarFiniteSlotFactors
import Bridge.PowerMarkedPresentation

/-!
# Marked presentations for all masks in a labelled pair

The finite-support construction gives one group-ring matrix per pair.
Each specialization represents the marked twist for that mask at
every finite precision. No hypothesis on the separate factors'
continuity, or on their local values away from the support, is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8900

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive Selmer.KummerPreimage Selmer.Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic Matrix
open Filter Function Topology ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k : ℕ}
local notation "K" => Coef.standard p.val k
local notation "N" => p.val ^ (k + 1)

theorem decode_mul (χ ψ : ProfileChar p k) (g : GQ) :
    decode p k (χ * ψ) (.ofMul g) =
      decode p k χ (.ofMul g) + decode p k ψ (.ofMul g) :=
  map_add (coord p k).symm (χ g).toAdd (ψ g).toAdd

section Masks
variable {I : Type}

def bitExponents (p : Nat.Primes) (k : ℕ) (b : I → Bool) : I → Fin (p.val ^ (k + 1)) :=
  fun i => if b i then 1 else 0

theorem decode_bit_prod (δ : I → ProfileChar p k) (b : I → Bool) (s : Finset I) (g : GQ) :
    decode p k (∏ i ∈ s, δ i ^ (b i).toNat) (.ofMul g) =
      ∑ i ∈ s, bitExponents p k b i * decode p k (δ i) (.ofMul g) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact decode_zero_of_one _ _ rfl
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, decode_mul, ih]
    congr 1
    cases hb : b i
    · simp only [Bool.toNat_false, pow_zero, bitExponents, hb, Bool.false_eq_true,
        ↓reduceIte, zero_mul]
      exact decode_zero_of_one _ _ rfl
    · simp [bitExponents, hb]

variable [Fintype I]

theorem decode_bits (χ : ProfileChar p k) (δ : I → ProfileChar p k) (b : I → Bool) :
    total (decode p k χ) (fun i => decode p k (δ i)) (bitExponents p k b) =
      decode p k (χ * ∏ i, δ i ^ (b i).toNat) := by
  apply AddMonoidHom.ext
  intro g
  change total (decode p k χ) (fun i => decode p k (δ i)) (bitExponents p k b)
    (.ofMul g.toMul) = decode p k (χ * ∏ i, δ i ^ (b i).toNat) (.ofMul g.toMul)
  rw [total_apply, decode_mul, decode_bit_prod]

end Masks

variable {G : Type} [CommGroup G] [Fintype G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (odd : 3 ≤ p.val)
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))

section Presentation

variable {I : Type} [Fintype I] [DecidableEq I]

/-- One simultaneous integral matrix, with its actual marked interpretation
for every bit vector and every quotient of the skew-Hermitian space. -/
def SwitchPresentation (φ : (I → Bool) → MarkedExt G) (d : ℕ) : Prop :=
  ∃ Δ : Matrix (Fin d) (Fin d)
      (GroupRing (CycloRing p k) (Selmer.SwitchRing.Switches I (N))), Δᴴ = -Δ ∧
    Δ.map (Selmer.SwitchRing.residue (Selmer.SwitchRing.Switches I (N)) (K).C.ρ) = 0 ∧
    ∀ b : I → Bool, ∃ Y : SkewHerm p k d,
      Y.1 = Δ.map (specialize (K).C.root (bitExponents p k b)) ∧
      dimension ℓ (family E p k odd ℓ) (φ b) = d ∧
      ∀ (m : ℕ) (C : Codes p k d m),
        Presents ℓ (family E p k odd ℓ) C (φ b) (C.encode Y)

/-- Baseline dimension is the only dimension hypothesis. -/
theorem present_switches (hi : (Curve.residual E p).IsIrreducible)
    (base : MarkedExt G) (φ : (I → Bool) → MarkedExt G) (δ : I → ProfileChar p k)
    (ht : ∀ i, IsLocallyConstant (δ i))
    (h : LocalSwitches E (ℓ.comp base.1) δ)
    (he : ∀ b, ℓ.comp (φ b).1 = ℓ.comp base.1 * ∏ i, δ i ^ (b i).toNat)
    {d : ℕ} (hd : dimension ℓ (family E p k odd ℓ) base = d) :
    SwitchPresentation E odd ℓ φ d := by
  have hs : ECPoints.Conductor.Primitive.size E p k (decode p k (ℓ.comp base.1)) = d :=
    (ECPoints.Conductor.Primitive.dimension_eq E p k odd hi ℓ base).symm.trans hd
  rw [← hs]
  obtain ⟨Δ, sk, red, hall⟩ := simultaneous_supported E (ℓ.comp base.1) δ odd hi
    ((MarkedData.lc base).comp ℓ) ht h
  refine ⟨Δ, sk, red, fun b => ?_⟩
  obtain ⟨Y, hY, hy⟩ := hall (bitExponents p k b)
  have hf := (decode_bits (ℓ.comp base.1) δ b).trans (congrArg (decode p k) (he b).symm)
  have hw := hy (ℓ.comp (φ b).1) ((MarkedData.lc (φ b)).comp ℓ) hf
  exact ⟨Y, hY, ECPoints.Conductor.Primitive.witness E p k odd ℓ (φ b) hw⟩

end Presentation

namespace ProfileFactors

open Selmer.Boxes

variable {E odd ℓ}
    {D : Type} {I : D → Type} {X L : (d : D) → I d → Type}
    [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)]
    {v : ∀ d i, X d i → L d i} {mark : Draw X → MarkedExt G}
    (F : ProfileFactors E ℓ v mark)

/-- The actual mask draw in the two-copy experiment. -/
def switched (v : ∀ d i, X d i → L d i) (mark : Draw X → MarkedExt G)
    (z : Pair v) (b : I z.1 → Bool) : MarkedExt G :=
  mark (flipped v ⟨z.1, z.2, b⟩)

omit [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)] in
theorem switched_mask (s : ∀ d, (∀ i, L d i) → I d → Bool) (z : Pair v) :
    switched v mark z (s z.1 z.2.1) = mark (choose v s z) := rfl

omit [∀ d, Fintype (I d)] [∀ d, DecidableEq (I d)] in
theorem switched_pick (z : Pair v) (b : I z.1 → Bool) :
    switched v mark z b =
      mark ⟨z.1, Exposure.pick b (left v z).2 (right v z).2⟩ := by
  apply congrArg mark
  apply congrArg (Sigma.mk z.1)
  funext i
  cases hb : b i <;> simp [Exposure.forget, Exposure.pick, hb, left, right]

include F in
/-- Direct application on the same pair data as `choose_profile`. -/
theorem present_pair (hi : (Curve.residual E p).IsIrreducible)
    (z : Pair v) {d : ℕ}
    (hd : dimension ℓ (family E p k odd ℓ) (mark (left v z)) = d) :
    SwitchPresentation E odd ℓ (switched v mark z) d := by
  apply present_switches E odd ℓ hi (mark (left v z)) _
    (F.variation z.1 (left v z).2 (right v z).2)
    (F.variation_lc _ _ _) (F.paired_localSwitches z) _ hd
  intro b
  rw [switched_pick]
  exact F.pick_eq _ _ _ b

end ProfileFactors
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.decode_bits
#print axioms ECPoints.Conductor.HaarFinite.present_switches
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.switched_pick
#print axioms ECPoints.Conductor.HaarFinite.ProfileFactors.present_pair
