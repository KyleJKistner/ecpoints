import Bridge.PowerReplacementTwoCounts
import Bridge.CurveDescent

/-!
# A uniform screen depending only on the old set of primes

It is enough to test degree-p² Galois extensions of the fixed lower
field with a prescribed support bound. The same bound is available
on every subfield. Subfields of prime-to-p relative degree over any
common base already lie in the lower field.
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

namespace Split

/-- A field tested by the common support screen. -/
structure Candidate (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
    (S : Finset Nat.Primes) (P : ℕ) (K : IntermediateField ℚ QB) : Prop where
  number : NumberField K
  galois : IsGalois ℚ K
  above : lower E p n ≤ K
  degree : finrank ℚ K = finrank ℚ (lower E p n) * p.val^2
  support : ∀ L : IntermediateField ℚ QB, ∀ [NumberField L], L ≤ K →
    let D := levelD E p n 1
    Discriminant.radical S L ∣ P ∧
       (discr L).natAbs ≤ (D.factorial * ∏ r ∈ S, r.val) ^ D * (Discriminant.radical S L) ^ D

variable {n P : ℕ} {S : Finset Nat.Primes} {K : IntermediateField ℚ QB}
  (H : Candidate E p n S P K)

theorem Candidate.relative (H : Candidate E p n S P K) :
    relativeFinrank H.above = p.val^2 := by
  let _ := (lower_galois E p n).1
  apply Nat.mul_left_cancel (finrank_pos (R := ℚ) (M := lower E p n))
  rw [over_mul,H.degree]

theorem Candidate.descent (H : Candidate E p n S P K)
    {B L : IntermediateField ℚ QB} [FiniteDimensional ℚ B] (hb : B ≤ lower E p n)
    (hl : B ≤ L) (hk : L ≤ K) (hd : ¬p.val ∣ relativeFinrank hl) :
    L ≤ lower E p n := by
  obtain ⟨_,_⟩ := lower_galois E p n
  exact prime_to_p_subfield p hb H.above hl hk ⟨2,H.relative⟩ hd

def Regular (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
    (S : Finset Nat.Primes) (P : ℕ) (I : Band) : Prop :=
  I.enough (lower E p n) ∧ ∀ K, Candidate E p n S P K → I.few K

theorem Regular.dvd {P Q : ℕ} {I : Band} (h : Regular E p n S P I) (d : Q ∣ P) :
    Regular E p n S Q I := by
  refine ⟨h.1, fun K hK => h.2 K { hK with support := ?_ }⟩
  intro L _ le
  have hh := hK.support L le
  exact ⟨hh.1.trans d,hh.2⟩

end Split
open Positions

namespace Intervals

variable {X : Fin m → Type} [∀ i, Fintype (X i)] (B : Intervals E p d m X)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)

include odd hi covers in
theorem test_of_regular (i : Fin m) (y : Row X) (n : ℕ) (I : Split.Band)
    (read : I.Reads (Split.lower E p n) (B.prime i) (B.w i))
    (reg : Split.Regular E p n S ((B.draw y).product i.val) I) :
    B.test i y := by
  apply B.test_of_split i y n I read odd hi reg.1
  intro z hz ne
  obtain ⟨num,gal⟩ := Split.upper_galois E p n z
  exact reg.2 (Split.upper E p n z) ⟨num,gal,Split.inclusion E p n z,
    Split.degree E p n z odd hi ne,
    fun L _ le => (B.draw y).A.support _ S covers n z hz L le⟩

end Intervals
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Split.Candidate.descent
#print axioms ECPoints.PowerLocal.Replacement.Split.Regular.dvd
#print axioms ECPoints.PowerLocal.Replacement.Intervals.test_of_regular
