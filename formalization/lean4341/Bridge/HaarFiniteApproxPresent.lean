import Bridge.HaarFiniteApprox

/-!
# A finite realizing witness for the same integral presentation

Adapt the adic presentation argument to retain extra evidence carried by
each finite matrix. A single finite witness chosen at positive depth
serves all quotient precisions and all evaluations through the residue field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 8900

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Global ECPoints.Global.RelativeVariety Residues
open Selmer Selmer.Primitive Selmer.KummerPreimage Selmer.Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Matrix
open Filter Function Topology ECPoints.PrimePowerSwitch ECPoints.RelativeTwist
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
local notation "K" => Coef.standard p.val k
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)
local notation "B₀" => RelativeTwist.kernel (pow_succ p.val k)

variable (β : (I → Fin (p.val ^ (k + 1))) → Additive GQ →+ Fin (p.val ^ (k + 1)))

/-- The simultaneous finite presentation with its matrix kept explicit. -/
def FinitePresent (n : ℕ) (A : FiniteSwitchMatrix p k d (n + 1) I) : Prop :=
  Aᴴ = -A ∧ A.map (Frame.ρ (K).C (Nat.succ_pos n) I) = 0 ∧
    ∀ e : I → Fin (N), RelativeTwist.Presents E p k (β e) (K) (n + 1)
      (A.map (specialize ((K).C.reduced_root (n + 1)) e))

/-- A cofinal selection of genuine finite witnesses. The additional property
P may refer to the chosen geometric charts and to the residual basis. -/
def HasFiniteWitness (P : ∀ n, FiniteSwitchMatrix p k d (n + 1) I → Prop)
    (Δ : SwitchMatrix p k d I) : Prop :=
  ∀ b : ℕ, ∃ n ≥ b, ∃ A, P n A ∧ SameResidues Δ ((K).C.residue (Nat.succ_pos n)) A

theorem integral_with_witness (odd : 3 ≤ p.val)
    (P : ∀ n, FiniteSwitchMatrix p k d (n + 1) I → Prop)
    (all : ∀ n, ∃ A, P n A ∧ FinitePresent E β n A) :
    ∃ Δ : SwitchMatrix p k d I, HasFiniteWitness P Δ ∧ Δᴴ = -Δ ∧
      Δ.map (Selmer.SwitchRing.residue (Γ) (K).C.ρ) = 0 ∧
      ∀ e : I → Fin (N), ∃ Y : SkewHerm p k d, Y.1 = Δ.map (specialize (K).C.root e) ∧
        ∀ (f : ProfileChar p k) (lc : IsLocallyConstant f),
          β e = decode p k f → ECPoints.Conductor.Primitive.Realizes E p k odd f lc Y := by
  choose A hP hA using all
  obtain ⟨Δ, ap⟩ := Adic.approximate (K).C A (K).complete
  have skew := ap.skew (fun n => (hA n).1)
  have min₀ := ap.minimal (fun n => (hA n).2.1)
  refine ⟨Δ, ?_, skew, min₀, fun e => ?_⟩
  · intro b
    obtain ⟨n, hn, hs⟩ := sameResidues_of_approximates ap b
    exact ⟨n, hn, A n, hP n, hs⟩
  let Y := Δ.map (specialize (K).C.root e)
  have sk : Yᴴ = -Y := by
    unfold Y
    ext i j
    rw [conjTranspose_apply, map_apply, ← specialize_star _ _ (K).C.unitary,
      ← conjTranspose_apply, skew, neg_apply, map_neg, neg_apply, map_apply]
  have small : ∀ i j, (K).C.π ∣ Y i j := by
    have comp : (K).C.ρ.comp (specialize (K).C.root e) =
        Selmer.SwitchRing.residue (Γ) (K).C.ρ :=
      specialize_residue ((Nat.irreducible_iff_nat_prime _).mpr p.property)
        (rfl : (N) = p.val ^ (k + 1)) (ZMod.natCast_self p) _ _
    intro i j
    apply ((K).C.kernel _).mp
    change ((K).C.ρ.comp (specialize (K).C.root e)) (Δ i j) = 0
    rw [comp]
    exact congrFun (congrFun min₀ i) j
  refine ⟨⟨Y, small, sk⟩, rfl, ?_⟩
  have geom : ∀ D : RelativeVariety.Model E p k (β e),
      letI := D.dualModule (K) odd
      Nonempty (Coker Y ≃ₗ[CycloRing p k] (D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) := by
    intro D
    let := RelativeTwist.selModule E p k (β e) (K)
    let V := RelativeTwist.sel (B₀) E p (β e)
    let := Characters.contragredient p.val (K).A V
    let := D.dualModule (K) odd
    have sep := Characters.periodic_separated p.val k (K) V
      (RelativeTwist.sel_primary E p (B₀) (β e))
    obtain ⟨iso⟩ := Adic.Approximates.present e ap (K).complete sep
      (fun n => (hA n).2.2 e)
    exact ⟨iso.trans (D.dualEquiv (K) odd)⟩
  intro f lc hf
  rw [hf] at geom
  exact geom (modelAll E p k (decode p k f) (decode_lc p k f lc))

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.integral_with_witness
