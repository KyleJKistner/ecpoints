import Bridge.PowerReplacementCandidate
import Bridge.PowerReplacementPast

/-!
# Charging failures to the old marked support

A failed one-coordinate test can be charged to the bad-support event
of Selmer.Support without conditioning the conductor marginal. The bad
field may be any subfield of a single-class recording field. The final
marginal estimate belongs on the original sample, after recombination
of the strata.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support

namespace Assignment

variable (A : Assignment E p d) (T : Set Nat.Primes)

theorem product_dvd {M : ℕ} (h : ∀ q, ramified q A.seed → q.val ∣ M) : A.product T ∣ M := by
  have inj : Set.InjOn (fun q : Nat.Primes => q.val) (A.outside T : Set Nat.Primes) :=
    fun _ _ _ _ e => Subtype.ext e
  have he := Finset.prod_image (f := fun a : ℕ => a) inj
  rw [product,← he]
  apply Finset.prod_primes_dvd
  · intro a ha
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.prime_iff.mp q.property
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
    exact h q (A.active_of_hit ((A.mem_outside T q).mp hq).1).2.1

end Assignment

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)

namespace Split

/-- The analytic input. The lower count is for the one fixed field.
Any failure of the upper count supplies a bad subfield whose supported
radical contains the corresponding arithmetic support from F. -/
structure Detects (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
    (S : Finset Nat.Primes) (I : Band) (F : BadFields U good) (T : ℕ) : Prop where
  enough : I.enough (lower E p n)
  bad : ∀ (P : ℕ) (K : IntermediateField ℚ QB), Candidate E p n S P K → ¬ I.few K →
    ∃ (L : IntermediateField ℚ QB) (_ : NumberField L), L ≤ K ∧
      ∃ u, F.bad u ∧ T ≤ F.disc u ∧ rad (F.support u) ∣ Discriminant.radical S L

variable {F T}

theorem Detects.regular {n : ℕ} {S : Finset Nat.Primes} {I : Band}
    (h : Detects E p n S I F T) (P : ℕ)
    (safe : ∀ u, F.bad u → T ≤ F.disc u → ¬rad (F.support u) ∣ P) :
    Regular E p n S P I := by
  refine ⟨h.enough,fun K hK => ?_⟩
  by_contra fail
  obtain ⟨L,inst,le,u,bad,large,div⟩ := h.bad P K hK fail
  exact safe u bad large (div.trans (hK.support L le).1)

end Split

namespace Strip
variable {X : Fin m → Type} [∀ i, Fintype (X i)] (B : Strip E p d m X)

theorem prior_dvd (i : Fin m) (y : Row X) {M : ℕ}
    (h : ∀ q, ramified q (B.batch y).seed → q.val ∣ M) : B.prior i y ∣ M := by
  rw [← B.prior_eq]
  exact (B.intervals.draw y).A.product_dvd _ h

variable (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S) (n : Fin m → ℕ)
  (I : Fin m → Split.Band)
  (read : ∀ i, (I i).Reads (Split.lower E p (n i)) (B.intervals.prime i) (B.w i))
  (detect : ∀ i, Split.Detects E p (n i) S (I i) F T)

include odd hi covers read detect in
theorem charge (y : Row X) (h : B.intervals.failed y) : F.exceptional B.prior T y := by
  obtain ⟨i,h⟩ := h
  by_contra no
  have reg := (detect i).regular (B.prior i y) fun u hu large dvd => no ⟨i,u,hu,large,dvd⟩
  rw [← B.prior_eq] at reg
  exact h (B.intervals.test_of_regular odd hi S covers i y _ _ (read i) reg)

include odd hi covers read detect in
theorem tail {u δ : ℚ} (w : Window u δ (c₃ E p) (m + B.base.hits.card) m)
    (small : 1580*δ ≤ 337*u) (r : ℕ) :
    mass (weight B.w) (fun y => r ≤ finrank (ZMod p) ((B.batch y).assignment.space ∅)) ≤
      mass (weight B.w) (F.exceptional B.prior T) + (13/2) * (∑ y, weight B.w y) / 2^r := by
  apply (B.upper odd hi w small r).trans
  exact add_le_add_left (mass_mono B.intervals.model.nonneg
    (B.charge F T odd hi S covers n I read detect)) _

end Strip
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Strip.prior_dvd
#print axioms ECPoints.PowerLocal.Replacement.Strip.charge
#print axioms ECPoints.PowerLocal.Replacement.Strip.tail
