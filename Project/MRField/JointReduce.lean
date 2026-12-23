import MRField.JointSample

/-!
# Forgetting part of a joint reading

The reduced power of Frobenius and the reduced conjugator describe
the reading in every finite quotient. Both reductions preserve the
uniform marginal law.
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


section Group
variable {D : Type} [Group D]

omit [Fintype G] in
theorem rotate_map (proj : G →* D) (h : n ∣ N) (e : ∀ d : D, d ^ n = 1)
    (x : G) (a : (ZMod N)ˣ) :
    proj (rotate a x) = rotate (ZMod.unitsMap h a) (proj x) := by
  rw [rotate,rotate,map_pow]
  apply pow_eq_pow_of_modEq _ (e _)
  rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,ZMod.natCast_val,
    ← ZMod.unitsMap_val h]

omit [Fintype G] in
theorem rotate_read_map (proj : G →* D) (h : n ∣ N) (e : ∀ d : D, d ^ n = 1)
    (q : GK L →* G) (hc : Clear L r) (v : ↥(ones L r)) (x : G) (a : (ZMod N)ˣ) :
    proj (rotate a (read q hc v x)) =
      rotate (ZMod.unitsMap h a) (read (proj.comp q) hc v (proj x)) := by
  rw [rotate_map proj h e,Frobenius.read,Frobenius.read,map_mul,map_mul,map_inv,MonoidHom.comp_apply]

variable [Fintype D]

theorem uniform_sum (proj : G →* D) (h : Function.Surjective proj) (f : D → ℝ) :
    (∑ x, f (proj x)) = (Fintype.card G : ℝ) / Fintype.card D * ∑ y, f y := by
  have aux (y : D) : ∑ x, f (y * proj x) = ∑ x, f (proj x) := by
    obtain ⟨x,rfl⟩ := h y
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft x) (f ∘ proj)
  have aux' (x : G) : ∑ y, f (y * proj x) = ∑ y, f y :=
    Equiv.sum_comp (Equiv.mulRight (proj x)) f
  have he : (∑ y : D, ∑ x : G, f (y * proj x)) =
      (∑ x : G, ∑ y : D, f (y * proj x)) := sum_comm
  simp_rw [aux,aux',sum_const,card_univ,nsmul_eq_mul] at he
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity : (Fintype.card D:ℝ) ≠ 0),mul_comm]
  exact he

end Group

end Sites
end MRField
#print axioms MRField.Sites.uniform_sum
