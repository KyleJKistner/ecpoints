import MRField.History

/-!
# Sampling the image of a joint observation

Only the cardinality of the image matters. This includes old tests
which are functions of several coordinates in the same quotient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Local Prime.PIT Place Primes Finset Ray
variable {K : Type} [Field K] [NumberField K]
  {L : IntermediateField ℚ ℂ} [NumberField L] [Algebra K L] [IsGalois K L]
  {v : FinPlace K} {r : Nat.Primes} {w : FinPlace L}

open Symbols Frobenius CyclicTests Real
open OAI.NumberTheory.RankCircuits.PNT
variable {I : Type} [Fintype I] {m n : ℕ} [NeZero m] [NeZero n]
  {ζ : L} {S : Finset (FinPlace K)} {t : I → FinPlace K} {α : I → Kˣ}
  {R : Finset Nat.Primes} {u z Y δ : ℝ}

open Primes.Cells Euler
variable {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {H W U : ℝ} {i j J : ℕ} {q : GK L →* G}
  {A : Type} {c : Atom K m → A} {b : A}


variable {X C : ℝ} {D : Type} [Group D] {f : GK L →* D}

omit [Fintype G] in
theorem Budget.apply (budget : Budget L N U X C i) [Fintype G]
    (hq : IsLocallyConstant q) (hs : Function.Surjective q)
    (hexp : ∀ g : G, g ^ N = 1) (hg : (Nat.card G : ℝ) ≤ C^i)
    (a : Avoid L R) (b : Quiet q R) (hr : (R.card : ℝ) ≤ C^i)
    (hb : ∀ r ∈ R, (r.val:ℝ) ≤ max U (2*X)) (j : ℕ) :
    Law (traceOf q a : Trials L G N R U i j → G) (endpt U i j) (width i) (rate N) := by
  obtain ⟨M,hM,hm⟩ := intermediate hq ⊥
  rw [Nat.card_eq_fintype_card] at hg
  exact budget G q hq hs hexp hg M hm R ((avoid_iff hm).mpr ⟨a,b⟩) hr hb j a

abbrev ImageOf (q : GK L →* G) (f : GK L →* D) := ↥(q.prod f).range

def leftProj (q : GK L →* G) (f : GK L →* D) : ImageOf q f →* G :=
  (MonoidHom.fst G D).comp (q.prod f).range.subtype

def rightProj (q : GK L →* G) (f : GK L →* D) : ImageOf q f →* D :=
  (MonoidHom.snd G D).comp (q.prod f).range.subtype

omit [Fintype G] [NeZero n] in
theorem Budget.join (budget : Budget L N U X C i)
    [Fintype (ImageOf q f)] (hq : IsLocallyConstant q) (hf : IsLocallyConstant f)
    (he : ∀ g : G, g ^ N = 1) (d : n ∣ N) (he' : ∀ y : D, y ^ n = 1)
    (hg : (Nat.card (ImageOf q f) : ℝ) ≤ C^i)
    (a : Avoid L R) (b : Quiet q R) (b' : Quiet f R) (hr : (R.card : ℝ) ≤ C^i)
    (hb : ∀ r ∈ R, (r.val:ℝ) ≤ max U (2*X)) (j : ℕ) :
    Law (traceOf (q.prod f).rangeRestrict a :
      Trials L (ImageOf q f) N R U i j → ImageOf q f) (endpt U i j) (width i) (rate N) :=
  budget.apply (join_lc hq hf) (q.prod f).rangeRestrict_surjective
    (join_exp he d he') hg a (b.join b') hr hb j

omit [Fintype G] [NumberField L] in
theorem joint_projections (q : GK L →* G) (f : GK L →* D) :
    (leftProj q f).comp (q.prod f).rangeRestrict = q ∧
    (rightProj q f).comp (q.prod f).rangeRestrict = f := ⟨rfl,rfl⟩

end Sites
end MRField
#print axioms MRField.Sites.Budget.join
