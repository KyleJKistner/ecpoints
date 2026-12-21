import Bridge.HaarFiniteJetMarks
import Bridge.HaarFiniteJetTest

/-!
# Choosing the replacement class from the baseline alone

Only old ramified sites and a silent baseline element enter the word
construction. The geometric target is evaluated later on any pair of
actual marks that realizes the prescribed classes. No provisional
replacement prime or marked roots are needed to choose the word.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7100
set_option maxErrors 6

namespace ECPoints.Conductor.HaarFinite

open Selmer Frobenius KummerAction ActionSwitch.Sources Boundary ProjectiveTables OldPrimes
open DualNumber TrivSqZeroExt Matrix
open scoped Classical Selmer.Pairing

variable {k : Type} {d : ℕ} {R Γ S W F : Type*}
  [Field k] [CommRing R] [StarRing R] [Algebra k R]
  [Group Γ] [Field F] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ (Fin d)}
  {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S} {old : Finset S}
  (P : KummerAction.Family D L A old)
  (eqχ : c.χ = D.cyclo L (algebraMap k R)) (odd : (2 : k) ≠ 0)
  (u : S → Fin d → W) (hu : OldData A old c u)

def oldCochain : Cochain f Γ (Fin d) :=
  let half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  (P.kummer (algebraMap k R) eqχ).prepare c u
    (show (JetRing.half k R).fst + (JetRing.half k R).fst = 1 from half)

include hu in
theorem old_symmetric : (oldCochain P eqχ odd u).Symmetric := by
  have half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  exact ((P.kummer (algebraMap k R) eqχ).simultaneous c u
    (show (JetRing.half k R).fst + (JetRing.half k R).fst = 1 from half) hu).2.2.2.1

variable {T : Type*} [AddCommGroup T] [Finite W]

/-- Conditions on the final places, expressed using the old tuple. -/
def MatchesOld (χ : Γ →* R) (g₀ g₁ : Γ)
    {A' : Sites Γ S} (B : KummerAction.Places D L A' old) : Prop :=
  (∀ v : old, B.prime v = P.prime v) ∧
  (∀ v : old, ∀ a' ∈ A'.inertia v, ∃ a ∈ A.inertia v, A.loc v a = A'.loc v a') ∧
  SameMarkedClass χ g₀ (A'.σ A'.q₀) ∧ SameMarkedClass χ g₁ (A'.σ A'.q₁)

include hu in
theorem target_of_matches {g₀ g₁ : Γ} (h₀ : c.Silent g₀) (h₁ : c.Silent g₁)
    {A' : Sites Γ S} (B : KummerAction.Places D L A' old) (res : Residual A' old c T)
    (matchOld : MatchesOld P c.χ g₀ g₁ B) :
    target B eqχ odd = ((oldCochain P eqχ odd u).value g₁ -
      (oldCochain P eqχ odd u).value g₀)ᵀ := by
  obtain ⟨prime, inert, left, right⟩ := matchOld
  have eq (g x : Γ) (hg : c.Silent g) (hx : SameMarkedClass c.χ g x) :
      (correctedCochain B eqχ odd).value x = (oldCochain P eqχ odd u).value g := by
    obtain ⟨τ, ht, rfl⟩ := hx
    rw [(correctedCochain B eqχ odd).value_class hg ht]
    have half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
    refine old_prepared_value_eq c (P.kummer (algebraMap k R) eqχ)
      (B.family.kummer (algebraMap k R) eqχ) hu
      (B.old_data (algebraMap k R) c eqχ res) inert ?_
      (show (JetRing.half k R).fst + (JetRing.half k R).fst = 1 from half) g hg.1
    intro a ha v
    rw [eqχ] at ha
    exact radical_kummer_eq (B.radical v) (P.radical v) (prime v) ha
  rw [target_corrected, eq _ _ h₁ right, eq _ _ h₀ left]

include hu in
/-- A product of d commutators in the old action kernel gives the required
class. The premises quantify only over the old tuple and baseline element. -/
theorem baseline_translate {g₀ : Γ} (h₀ : c.Silent g₀)
    (Z : Matrix (Fin d) (Fin d) R) (hZ : Zᴴ = Z)
    {U H : Type*} [Group U] [CommGroup H] (inc : U →* Γ)
    (hL : ∀ a, c.L (inc a) = 1) (hχ : ∀ a, c.χ (inc a) = 1) (η : U →* H)
    (surj : Function.Surjective (fun a => c.x (inc a)))
    {e z : W} (unitPair : f.pair e z = 1) :
    ∃ w : List (U × U), w.length = d ∧ η (Translation.word w) = 1 ∧
      let g₁ := inc (Translation.word w) * g₀
      c.Silent g₁ ∧ c.L g₁ = c.L g₀ ∧ c.x g₁ = c.x g₀ ∧
      ∀ {A' : Sites Γ S} (B : KummerAction.Places D L A' old),
        Residual A' old c T → MatchesOld P c.χ g₀ g₁ B → target B eqχ odd = Z := by
  have half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  have hs : (JetRing.half k R).fst + (JetRing.half k R).fst = 1 := half
  have h := (oldCochain P eqχ odd u).realize_difference inc hL hχ η surj unitPair hs
    (old_symmetric P eqχ odd u hu) h₀ h₀
    (r := 1) (s := 1) (one_mul _) (star_one R) Z hZ
  obtain ⟨w, hw, he, hs', hl, hx, hv⟩ := h
  rw [Fintype.card_fin] at hw
  rw [one_smul] at hv
  refine ⟨w, hw, he, hs', hl, hx, ?_⟩
  intro A' B res matchOld
  exact (target_of_matches P eqχ odd u hu h₀ hs' B res matchOld).trans hv

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.old_symmetric
#print axioms ECPoints.Conductor.HaarFinite.target_of_matches
#print axioms ECPoints.Conductor.HaarFinite.baseline_translate
