import Bridge.NorthScalar
import Selmer.CycloArithmetic

/-!
# An exponent test at one precision

For a π-primary module the character quotient modulo π^m detects an
exponent bound π^r whenever r < m. No generation or finiteness of
the module is required. An additive character on one element of order
p extends by divisibility, which is enough to witness every failure.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.Characters
open Selmer Selmer.Duality Function

variable {A : Type*} [AddCommGroup A] (p : ℕ) [hp : Fact p.Prime]

theorem separates {x : A} (hx : x ≠ 0) (kill : p • x = 0) :
    ∃ f : A →+ Pruefer p, f x ≠ 0 := by
  have ord : addOrderOf x = p :=
    ((Nat.dvd_prime hp.out).mp (addOrderOf_dvd_of_nsmul_eq_zero kill)).resolve_left
      (fun h => hx (AddMonoid.addOrderOf_eq_one_iff.mp h))
  obtain ⟨f,hf⟩ := (Pruefer.divisible p).prescribe x (fraction p 1) (by
    intro i hi
    rw [fraction_zero,pow_one,← ord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hi)
  refine ⟨f,?_⟩
  rw [hf]
  have h : (1 : ℤ) • fraction p 1 ≠ 0 := by
    rw [Ne,fraction_zero,pow_one]
    exact_mod_cast (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hp.out.one_lt)
  simpa using h

variable {J : Type} [CommRing J] [StarRing J] [Module J A]
  {N : ℕ} (C : Cyclo.Data J (ZMod p) N) {m r : ℕ}

omit [StarRing J] in
theorem kill_dvd {c d : J} {x : A} (h : c ∣ d) (hx : c • x = 0) :
    d • x = 0 := by
  obtain ⟨b,rfl⟩ := h
  rw [mul_comm,mul_smul,hx,smul_zero]

theorem lower_kill (lt : r < m)
    (kill : ∀ f : ModScalar (StarDual A (Pruefer p)) (C.π ^ m), C.π ^ r • f = 0)
    (a : A) (ha : C.π ^ (r+1) • a = 0) :
    C.π ^ r • a = 0 := by
  have hm := kill_dvd (pow_dvd_pow C.π lt) ha
  have hs := kill_dvd (C.star_dvd m dvd_rfl) hm
  have hz : C.π • (star (C.π ^ r) • a) = 0 := by
    rw [← mul_smul]
    exact kill_dvd (by rw [pow_succ']; exact mul_dvd_mul_left _ (C.star_dvd r dvd_rfl)) ha
  have hpz : p • (star (C.π ^ r) • a) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul J]
    apply kill_dvd _ hz
    exact (C.kernel _).mp (by rw [map_natCast,ZMod.natCast_self])
  by_contra h
  have hn : star (C.π ^ r) • a ≠ 0 := fun he => h
    (kill_dvd (by rw [star_pow]; exact pow_dvd_pow_of_dvd C.associated.dvd r) he)
  obtain ⟨f,hf⟩ := separates p hn hpz
  let F : StarDual A (Pruefer p) := f
  let P := LinearMap.range (LinearMap.lsmul J (StarDual A (Pruefer p)) (C.π ^ m))
  have hzero := kill (P.mkQ F)
  rw [← map_smul] at hzero
  obtain ⟨g,hg⟩ := (Submodule.Quotient.mk_eq_zero P).mp hzero
  apply hf
  change (C.π ^ r • F) a = 0
  rw [← hg]
  change g (star (C.π ^ m) • a) = 0
  rw [hs,map_zero]

theorem detect_exponent (lt : r < m) (prim : ∀ a : A, ∃ n : ℕ, C.π ^ n • a = 0) :
    (∀ f : ModScalar (StarDual A (Pruefer p)) (C.π ^ m), C.π ^ r • f = 0) ↔
    ∀ a : A, C.π ^ r • a = 0 := by
  constructor
  · intro hk a
    obtain ⟨n,hn⟩ := prim a
    induction n generalizing a with
    | zero =>
      rw [pow_zero,one_smul] at hn
      rw [hn,smul_zero]
    | succ n ih =>
      rw [pow_succ,mul_smul] at hn
      exact lower_kill p C lt hk a (by rw [pow_succ,mul_smul]; exact ih _ hn)
  · intro bound x
    let P := LinearMap.range (LinearMap.lsmul J (StarDual A (Pruefer p)) (C.π ^ m))
    obtain ⟨f,rfl⟩ := P.mkQ_surjective x
    have h : C.π ^ r • f = 0 := by
      apply DFunLike.ext
      intro a
      change f (star (C.π ^ r) • a) = 0
      rw [kill_dvd (C.star_dvd r dvd_rfl) (bound a),map_zero]
    rw [← map_smul,h,map_zero]

omit [StarRing J] in
theorem kill_equiv {B : Type*} [AddCommGroup B] [Module J B]
    (e : A ≃ₗ[J] B) (x : J) : (∀ a : A, x • a = 0) ↔ ∀ b : B, x • b = 0 := by
  constructor
  · intro k b
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [← map_smul,k,map_zero]
  · intro k a
    exact e.injective (by rw [map_smul,k,map_zero])

theorem sav_exponent (lt : r < m) (prim : ∀ a : A, ∃ n : ℕ, C.π ^ n • a = 0) :
    letI := contragredient p J A
    (∀ f : ModScalar (A →+ SAV.Selmer.QpZp p) (C.π ^ m), C.π ^ r • f = 0) ↔
      ∀ a : A, C.π ^ r • a = 0 := by
  let := contragredient p J A
  exact (kill_equiv (finiteDualEquiv p J A (C.π ^ m)) _).symm.trans
    (detect_exponent p C lt prim)

end ECPoints.Global.Characters

#print axioms ECPoints.Global.Characters.separates
#print axioms ECPoints.Global.Characters.detect_exponent
#print axioms ECPoints.Global.Characters.sav_exponent
