import Selmer.SwitchOriginal
import Bridge.HaarFiniteJetStable

/-!
# Kummer normalization and the two marked places

The target uses the corrected cup primitive in the original arithmetic
comparison. Silence and symmetry are consequences of the same residual
hypotheses used there. This module constructs a group element whose
Frobenius value works and spells out the remaining prime-selection test.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 8600

namespace ECPoints.Conductor.HaarFinite

open Selmer Frobenius KummerAction ActionSwitch.Sources Boundary ProjectiveTables
open DualNumber TrivSqZeroExt Matrix
open scoped Classical Selmer.Pairing

variable {k : Type} {d : ℕ} {R Γ S W F : Type*}
  [Field k] [CommRing R] [StarRing R] [Algebra k R]
  [Group Γ] [Field F] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ (Fin d)}
  {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S} {old : Finset S}
  (B : KummerAction.Places D L A old)
  (eqχ : c.χ = D.cyclo L (algebraMap k R))
  (odd : (2 : k) ≠ 0)

/-- Exactly the cochain used in `ActionSwitch.Sources.target`. -/
def correctedCochain : Cochain f Γ (Fin d) :=
  let half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  (B.family.kummer (algebraMap k R) eqχ).prepare c
    (fun v => c.primitive (A.σ v))
    (show (JetRing.half k R).fst + (JetRing.half k R).fst = 1 from half)

theorem target_corrected :
    target B eqχ odd =
      ((correctedCochain B eqχ odd).value (A.σ A.q₁) -
        (correctedCochain B eqχ odd).value (A.σ A.q₀))ᵀ := rfl

variable {T : Type*} [AddCommGroup T] [Finite W] (res : Residual A old c T)

include res in
theorem corrected_symmetric : (correctedCochain B eqχ odd).Symmetric := by
  have half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  exact ((B.family.kummer (algebraMap k R) eqχ).simultaneous c
    (fun v => c.primitive (A.σ v))
    (show (JetRing.half k R).fst + (JetRing.half k R).fst = 1 from half)
    (B.old_data (algebraMap k R) c eqχ res)).2.2.2.1

include res in
theorem corrected_silent (v : S) (hv : marked A v) :
    (correctedCochain B eqχ odd).Silent (A.σ v) :=
  B.silent (algebraMap k R) c eqχ res v (Or.inr hv)

include res in
/-- Construct a translated candidate with the right corrected value.
The marked baseline stays fixed. No existence of a prime is asserted. -/
theorem corrected_translate (Z : Matrix (Fin d) (Fin d) R) (hZ : Zᴴ = Z)
    {U H : Type*} [Group U] [CommGroup H] (inc : U →* Γ)
    (hL : ∀ u, c.L (inc u) = 1) (hχ : ∀ u, c.χ (inc u) = 1) (η : U →* H)
    (surj : Function.Surjective (fun u => c.x (inc u)))
    {e z : W} (unitPair : f.pair e z = 1) :
    ∃ w : List (U × U), w.length = d ∧ η (Translation.word w) = 1 ∧
      let g' := inc (Translation.word w) * A.σ A.q₁
      c.Silent g' ∧ c.L g' = c.L (A.σ A.q₁) ∧ c.x g' = c.x (A.σ A.q₁) ∧
        ((correctedCochain B eqχ odd).value g' -
          (correctedCochain B eqχ odd).value (A.σ A.q₀))ᵀ = Z := by
  have half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  have hs : (JetRing.half k R).fst + (JetRing.half k R).fst = 1 := half
  have h := (correctedCochain B eqχ odd).realize_difference inc hL hχ η surj unitPair hs
    (corrected_symmetric B eqχ odd res)
    (corrected_silent B eqχ odd res _ (Or.inl rfl))
    (corrected_silent B eqχ odd res _ (Or.inr rfl))
    (r := 1) (s := 1) (one_mul _) (star_one R) Z hZ
  obtain ⟨w, hw, he, hs', hl, hx, hv⟩ := h
  rw [Fintype.card_fin] at hw
  rw [one_smul] at hv
  exact ⟨w, hw, he, hs', hl, hx, hv⟩

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.target_corrected
#print axioms ECPoints.Conductor.HaarFinite.corrected_symmetric
#print axioms ECPoints.Conductor.HaarFinite.corrected_silent
#print axioms ECPoints.Conductor.HaarFinite.corrected_translate
