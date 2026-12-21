import Selmer.PrimeAdvanceTail

/-!
# Conditional selection at every exposure from summatory estimates

The assertions quantify over all subsets of the completed supports.
The support of a particular test is still the currently observed one.
The union over completed samples bounds the discarded mass only.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.PrimeWindow
open Finset Support Boxes Conductors
open scoped Classical

variable {U : Type} {good : ℕ → Prop}

/-- Some fixed outside set and some observed subset of the two
completed conductors allow a failure of the uniform prime law. -/
def Fails (F : BadFields U good) (T m r D Q d c J b b₀ l : ℕ) (ε K : ℚ)
    (Y₀ N : ℕ) (a b' : Finset ℕ) : Prop :=
  ∃ O ⊆ a, ∃ P ⊆ a ∪ b', ¬AtSupport F T m r D Q d c J b b₀ l ε K Y₀ N O P

set_option maxHeartbeats 1000000 in
/-- Uniformly in the retained boxes, cutoff, assignment of vectors to
marks, test fields, feasible conditions and exposure rules. The input
does not posit any divisor probability, support length bound, conditional
density, class increment, scalar restriction group, or bound on the
number of exposures. The conclusions are for the two original measures
before conditioning on the absence of exceptional histories. -/
theorem every_exposure (F : BadFields U good) {m r D Q W : ℕ} {C : ℚ}
    (hm : 0 < m) (hr : 0 < r) (hD : 0 < D) (hQ : 0 < Q)
    (hC : 0 ≤ C) (hW : 0 < W) (A : ℚ)
    (d c J b b₀ l : ℕ) {ε K : ℚ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ T₀ Ymin : ℕ, ∀ T ≥ T₀, ∀ Y₀ ≥ Ymin,
    ∀ {N : ℕ} {pool : Finset ℕ} {H : ℚ} {M : ℕ → Type} [∀ p, Fintype (M p)],
      Admissible good pool → (∑ p ∈ pool, 1 / (p : ℚ)) ≤ A * T →
      Growth (marks M) pool N C H →
      (∀ p, Prime p → good p → marks M p ≤ W) → 0 < Conductors.count (marks M) pool N →
      ∀ {B : Type} {I : B → Type} {X L : (t : B) → I t → Type}
        [Fintype B] [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
        [∀ t i, Fintype (X t i)] [∀ t i, DecidableEq (L t i)] [∀ t i, Fintype (L t i)]
        (outside : B → Finset ℕ) (q : ∀ t i, X t i → ℕ) (v : ∀ t i, X t i → L t i),
      let supp := fun x : Draw X => primes outside q x univ
      let bad := Fails F T m r D Q d c J b b₀ l ε K Y₀ N
      let ρ := outsideMass (Conductors.count (marks M) pool N) X
      Encoding M pool N supp →
        mass (original ρ X) (fun x => bad (supp x) (supp x)) < ε ∧
        mass (paired ρ v) (fun z => bad (supp (left v z)) (supp (right v z))) < ε := by
  obtain ⟨T₁,law⟩ := uniform_law F hm hr hD hQ d c J b b₀ l hε hK
  obtain ⟨T₂,Ymin,safe⟩ := all_safe F hC hW A hε
  refine ⟨T₁+T₂,Ymin,?_⟩
  intro T hT Y₀ hY N pool H M _ valid harmonic growth few pos
    B I X L _ _ _ _ _ _ outside q v supp bad ρ E
  have hρ (t : B) : 0 ≤ ρ t := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hμ (x : Draw X) : 0 ≤ original ρ X x := div_nonneg (hρ _) (Nat.cast_nonneg _)
  have h := original_marginal outside q E valid growth hC few pos
  have bound {Ω : Type} [Fintype Ω] (V : Copies Ω good C W)
      (i j : Ω → Draw X) (h₁ : ∀ z, V.left z = rad (supp (i z)))
      (h₂ : ∀ z, V.right z = rad (supp (j z))) :
      mass V.weight (fun z => bad (supp (i z)) (supp (j z))) < ε := by
    refine lt_of_le_of_lt (mass_mono V.nonneg ?_)
      (safe T (by omega) Y₀ hY valid harmonic V _ _
        (fun z => E.valid (i z)) (fun z => E.valid (j z)) h₁ h₂)
    rintro z ⟨O,ho,P,hp,fail⟩ ok
    exact fail (law T (by omega) (ok O ho P hp))
  exact ⟨bound (diagonal hμ h) id id (fun _ => rfl) (fun _ => rfl),
    bound (completed ρ v hρ h) (left v) (right v) (fun _ => rfl) (fun _ => rfl)⟩

end Selmer.PrimeWindow
#print axioms Selmer.PrimeWindow.every_exposure
