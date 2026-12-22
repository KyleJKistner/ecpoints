import Bridge.PowerReplacementRationalEncode
import Bridge.PowerReplacementRationalCyclePair

/-!
# One scalar per class suffices in the two-field error

For a width-one element b, the displacement (b-1)x is in a line. Equal
displacements imply identical possible affine lifts fixing these points.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs
open Filter
open scoped Topology Classical
open ECPoints.Curve.Record OAI.NumberTheory.RankCircuits XL North Reef
open ECPoints.Exclusion.PrimeIdeals
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module IntermediateField NumberField
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n : ℕ) {B : Type} [CommGroup B] (ψ : (ECPoints.Curve.Record.level p n).ker →* B)
    {m : ℕ} (z : Fin m → Cycle E p)
local notation "W₀" => (Fin m → Leaf p)
local notation "L₀" => residual E p
local notation "π₀" => MonoidHom.rangeRestrict (plane E p n ψ)

theorem line_card (A : Module.End (ZMod p) (Leaf p)) (hw : width p A = 1) :
    Nat.card (LinearMap.range (A-1)) = p.val := by
  have h := LinearMap.finrank_range_add_finrank_ker (A-1)
  unfold width at hw
  rw [Gamma.leaf_dim,hw] at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod,
    show Module.finrank (ZMod p) (LinearMap.range (A-1)) = 1 by omega,pow_one]

theorem line_point (b : (plane E p n ψ).range)
    (hb : b ^ p.val = 1) (hn : b ≠ 1) :
    let _ := move E p n ψ z
    ∃ τ : (W₀) → Fin m → ZMod p,
      ∀ x y, τ x = τ y → ∀ a, (π₀) a = b → a • x = x → a • y = y := by
  let _ := move E p n ψ z
  obtain ⟨g,rfl⟩ := (plane E p n ψ).rangeRestrict_surjective b
  let A := (L₀) g.val.val
  let D := (A - 1).rangeRestrict
  have hw := (plane_width E p n ψ g).mpr ⟨hb,hn⟩
  let _ := Fintype.ofFinite (LinearMap.range (A - 1))
  let e : LinearMap.range (A - 1) ≃ ZMod p := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_zmod]
    exact line_card p A hw)
  refine ⟨fun x i => e (D (x i)),?_⟩
  intro x y he a ha hx
  have hl := (plane_same E p n ψ a g).mp ha
  funext i
  have ex := congrFun hx i
  have hd := congrArg Subtype.val (e.injective (congrFun he i))
  change A (x i) - x i = A (y i) - y i at hd
  change (L₀) a.val.val (x i) - values E p z a.val.val i = x i at ex
  change (L₀) a.val.val (y i) - values E p z a.val.val i = y i
  rw [hl,sub_eq_iff_eq_add'] at ex ⊢
  exact sub_eq_iff_eq_add.mp (hd.symm.trans (sub_eq_iff_eq_add.mpr ex))

theorem line_count (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z)) :
    let _ := move E p n ψ z
    Nat.card (ECPoints.Exclusion.PrimeIdeals.Affine.Positions p (π₀) (W₀)) ≤
      (p.val+1) * p.val^m := by
  let _ := move E p n ψ z
  have h := ECPoints.Exclusion.PrimeIdeals.Affine.encoded_count p (π₀) (W₀)
    (plane_size E p n ψ) (transport E p n ψ z hp hi hz)
    (Fin m → ZMod p) (line_point E p n ψ z)
  rwa [Nat.card_fun,Nat.card_zmod,Nat.card_fin] at h

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.line_card
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.line_point
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.line_count
