import Bridge.HaarFiniteJetKummer

/-!
# Moving the two marked places while retaining the old primes

Only the old rational primes matter for the Kummer characters on the
cyclotomic kernel. Changing the chosen radicals leaves their restrictions
unchanged. A new place in the specified conjugacy class then realizes
the prescribed value in the original arithmetic target.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option maxErrors 6

namespace ECPoints.Conductor.HaarFinite

open Selmer Frobenius KummerAction ActionSwitch.Sources Boundary ProjectiveTables
open DualNumber TrivSqZeroExt Matrix
open scoped Classical Selmer.Pairing

variable {k : Type} {R Γ F : Type*} [Field k] [CommRing R] [Algebra k R]
  [Group Γ] [Field F] {D : Roots k F} {L : Γ →* (F →+* F)}

theorem radical_exponent_eq {q q' : ℕ} (X : Radical D q) (Y : Radical D q')
    (he : q = q') {g : Γ} (hg : D.χ L g = 1) :
    X.exponent L g = Y.exponent L g := by
  have ht : (X.α / Y.α) ^ D.p = 1 := by
    rw [div_pow, X.power, Y.power, he, div_self Y.hn]
  obtain ⟨a, ha⟩ := D.exhaust _ ht
  have h : L g (X.α / Y.α) = X.α / Y.α := by
    rw [← ha, ← D.action, hg, one_mul]
  rw [map_div₀, div_eq_div_iff ((map_ne_zero (L g)).mpr Y.nonzero) Y.nonzero] at h
  apply D.injective
  rw [X.action, Y.action, div_eq_div_iff X.nonzero Y.nonzero, h, mul_comm X.α]

theorem radical_kummer_eq {q q' : ℕ} (X : Radical D q) (Y : Radical D q')
    (he : q = q') {g : Γ} (hg : D.cyclo L (algebraMap k R) g = 1) :
    X.κ L (algebraMap k R) g = Y.κ L (algebraMap k R) g := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact Subsingleton.elim _ _
  have hg' : D.χ L g = 1 := (algebraMap k R).injective (hg.trans (map_one _).symm)
  exact congrArg (algebraMap k R) (radical_exponent_eq X Y he hg')

variable {d : ℕ} {S W T T' : Type*} [StarRing R] [AddCommGroup W] [Module R W]
  [Finite W] [AddCommGroup T] [AddCommGroup T']
  {f : Translation.Form R W} {c : Cochain f Γ (Fin d)}
  {A A' : Sites Γ S} {old : Finset S}
  (B : KummerAction.Places D L A old) (B' : KummerAction.Places D L A' old)
  (eqχ : c.χ = D.cyclo L (algebraMap k R)) (odd : (2 : k) ≠ 0)
  (res : Residual A old c T) (res' : Residual A' old c T')
  (inert : ∀ v : old, ∀ a' ∈ A'.inertia v, ∃ a ∈ A.inertia v, A.loc v a = A'.loc v a')
  (prime : ∀ v : old, B'.prime v = B.prime v)

include res res' inert prime in
theorem corrected_value_eq (g : Γ) (hg : c.χ g = 1) :
    (correctedCochain B' eqχ odd).value g = (correctedCochain B eqχ odd).value g := by
  have half := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  refine old_prepared_value_eq c (B.family.kummer (algebraMap k R) eqχ)
    (B'.family.kummer (algebraMap k R) eqχ)
    (B.old_data (algebraMap k R) c eqχ res) (B'.old_data (algebraMap k R) c eqχ res')
    inert ?_ (show (JetRing.half k R).fst + (JetRing.half k R).fst = 1 from half) g hg
  intro a ha v
  rw [eqχ] at ha
  exact radical_kummer_eq (B'.radical v) (B.radical v) (prime v) ha

/-- The cyclotomic scalar of the conjugator must be one. -/
def SameMarkedClass (χ : Γ →* R) (g x : Γ) : Prop :=
  ∃ τ : Γ, χ τ = 1 ∧ x = τ * g * τ⁻¹

include res res' inert prime in
theorem corrected_value_class {g x : Γ} (hg : c.Silent g) (hx : SameMarkedClass c.χ g x) :
    (correctedCochain B' eqχ odd).value x = (correctedCochain B eqχ odd).value g := by
  obtain ⟨τ, ht, rfl⟩ := hx
  rw [(correctedCochain B' eqχ odd).value_class hg ht]
  exact corrected_value_eq B B' eqχ odd res res' inert prime g hg.1

include res res' inert prime in
theorem target_of_classes {g : Γ} (hg : c.Silent g)
    (left : SameMarkedClass c.χ (A.σ A.q₀) (A'.σ A'.q₀))
    (right : SameMarkedClass c.χ g (A'.σ A'.q₁)) :
    target B' eqχ odd = ((correctedCochain B eqχ odd).value g -
      (correctedCochain B eqχ odd).value (A.σ A.q₀))ᵀ := by
  have h₀ := B.silent (algebraMap k R) c eqχ res A.q₀ (Or.inr (Or.inl rfl))
  rw [target_corrected, corrected_value_class B B' eqχ odd res res' inert prime hg right,
    corrected_value_class B B' eqχ odd res res' inert prime h₀ left]

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.radical_exponent_eq
#print axioms ECPoints.Conductor.HaarFinite.radical_kummer_eq
#print axioms ECPoints.Conductor.HaarFinite.corrected_value_eq
#print axioms ECPoints.Conductor.HaarFinite.target_of_classes
