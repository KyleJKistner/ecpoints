import MRField.JointScale

/-!
# Combining finite Galois histories

We work with the image in a product. Surjectivity onto the direct
product is neither required nor asserted.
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


variable {D : Type} [Group D] [Fintype D] {f : GK L →* D}
  {M : IntermediateField ℚ ℂ} [NumberField M]

def Quiet (q : GK L →* G) (R : Finset Nat.Primes) : Prop :=
  ∀ r : Nat.Primes, r ∉ R → ∀ (ρ : qbar →+* Qpbar r) (g : localGal L ρ),
    g.val ∈ inertia r.val → q (resK L ρ g) = 1

omit [Fintype G] [NumberField M] [NumberField L] in
theorem avoid_iff (h : Corresponds q ⊥ M) :
    Avoid M R ↔ Avoid L R ∧ Quiet q R := by
  refine ⟨fun a => ⟨a.below h.1,fun r hr ρ g hg => ?_⟩,?_⟩
  · exact Subgroup.mem_bot.mp ((h.2 _).mp (a r hr ρ hg))
  rintro ⟨a,b⟩ r hr ρ g hg
  let z : localGal L ρ := ⟨g,a _ hr ρ hg⟩
  exact (h.2 (resK L ρ z)).mpr (Subgroup.mem_bot.mpr (b r hr ρ z hg))

omit [Fintype G] [Fintype D] [NumberField L] in
theorem Quiet.join (a : Quiet q R) (b : Quiet f R) :
    Quiet (q.prod f).rangeRestrict R := by
  intro r hr ρ g hg
  exact Subtype.ext (Prod.ext (a _ hr ρ g hg) (b _ hr ρ g hg))

omit [Fintype G] [Fintype D] [NumberField L] in
theorem join_lc (a : IsLocallyConstant q) (b : IsLocallyConstant f) :
    IsLocallyConstant (q.prod f).rangeRestrict :=
  IsLocallyConstant.desc _ (Subtype.val : (q.prod f).range → G × D)
    (a.prodMk b) Subtype.val_injective

omit [Fintype G] [Fintype D] [NumberField L] [NeZero n] [NeZero N] in
theorem join_exp (e : ∀ g : G, g ^ N = 1) (d : n ∣ N)
    (e' : ∀ y : D, y ^ n = 1) (x : (q.prod f).range) : x ^ N = 1 := by
  apply Subtype.ext
  change x.val ^ N = 1
  exact Prod.ext (e x.val.1)
    (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (e' x.val.2)).trans d))

omit [NumberField L] in
theorem join_size (q : GK L →* G) (f : GK L →* D) :
    Nat.card (q.prod f).range ≤ Nat.card G * Nat.card D := by
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

omit [IsGalois K L] in
theorem marked_quiet (hζ : IsPrimitiveRoot ζ n) (h : ∀ r ∉ R, Safe S t L n r)
    (ha : ∀ u, Pole S (t u) (α u)) :
    Quiet (groupMap hζ (algebraMap K L) α) R := by
  obtain ⟨E,hE,he⟩ := intermediate (groupMap_lc hζ (algebraMap K L) α) ⊥
  exact ((avoid_iff he).mp (fun r hr => (h _ hr).extension ha he)).2

end Sites
end MRField
#print axioms MRField.Sites.marked_quiet
