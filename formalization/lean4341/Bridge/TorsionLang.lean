import Bridge.KummerRank
import Selmer.GeoIndex

/-!
# A finite-level Lang argument on primary torsion

An endomorphism of a finite abelian group has equally large kernel
and cokernel. A uniform bound on the kernel of the Frobenius difference
therefore makes it surjective on the union of the primary torsion levels.
Only finite torsion counts and divisibility in characteristic zero enter.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

namespace ECPoints.Local.Points
open OAI.NumberTheory.RankCircuits.XL Reef
open Selmer Selmer.KummerPreimage Function

section Finite
variable {T : Type} [AddCommGroup T] [Finite T]

theorem card_cokernel (f : T →+ T) :
    Nat.card (T ⧸ f.range) = Nat.card f.ker :=
  Nat.eq_of_mul_eq_mul_right Nat.card_pos
    (f.range.card_eq_card_quotient_mul_card_addSubgroup.symm.trans (Index.card_range f))

/-- A kernel bound on a finite prime-power group bounds the exponent needed
to clear every element of the cokernel. -/
theorem finite_lang {p n d : ℕ} (hp : p.Prime) (size : Nat.card T = p ^ n)
    (f : T →+ T) (small : Nat.card f.ker < p ^ (d + 1)) (x : T) :
    ∃ y, f y = (p ^ d) • x := by
  have dv : Nat.card f.ker ∣ p ^ n := size ▸ f.ker.card_addSubgroup_dvd_card
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hp).mp dv
  have hed : e ≤ d :=
    Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right hp.one_lt).mp (he ▸ small))
  have z : Nat.card (T ⧸ f.range) ∣ p ^ d := by
    rw [card_cokernel,he]
    exact Nat.pow_dvd_pow p hed
  let π := QuotientAddGroup.mk' f.range
  have hz : p ^ d • π x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_natCard _).trans z)
  rw [← map_nsmul] at hz
  exact (QuotientAddGroup.eq_zero_iff _).mp hz
end Finite

section Torsion
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {p : ℕ} (F : A →+ A) (r : A →+ B) (S : AddSubgroup B)

/-- The fixed points of `F` on each p-power kernel inject into the same finite subgroup `S`
under reduction. This yields an explicit torsion-level lift for `F - 1`. -/
theorem torsion_lang (hp : p.Prime) (fib : Fibrous A)
    (fin : Finite S)
    (fix : ∀ x : A, F x = x → r x ∈ S)
    (det : ∀ (x : A) (n : ℕ), (p ^ n) • x = 0 → r x = 0 → x = 0)
    (m : ℕ) (x : A) (hx : (p ^ m) • x = 0) :
    ∃ y : A, F y - y = x ∧ (p ^ (m + padicValNat p (Nat.card S))) • y = 0 := by
  let d := padicValNat p (Nat.card S)
  let n := m + d
  let U := (nsmulAddMonoidHom (α := A) (p ^ n)).ker
  have hu : Finite U := fib.finite (pow_ne_zero n hp.ne_zero) 0
  have card : Nat.card U = p ^ (n * 2) := by
    rw [pow_mul]
    exact fib _ (pow_ne_zero n hp.ne_zero) _
  let D : U →+ U := ((F - AddMonoidHom.id A).comp U.subtype).codRestrict U (by
    intro t
    change (p ^ n) • (F t.val - t.val) = 0
    have ht : (p ^ n) • t.val = 0 := t.property
    rw [smul_sub, ← map_nsmul, ht, map_zero, sub_self])
  let j : D.ker →+ S := (r.comp (U.subtype.comp D.ker.subtype)).codRestrict S
    (fun t => fix t.val.val
      (sub_eq_zero.mp (congrArg Subtype.val (AddMonoidHom.mem_ker.mp t.property))))
  have inj : Injective j := by
    intro s t e
    apply Subtype.ext
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply det _ n
    · exact U.sub_mem s.val.property t.val.property
    · rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val e
  have bound : Nat.card D.ker < p ^ (d+1) := by
    have hdiv : Nat.card D.ker ∣ p ^ (n * 2) := card ▸ D.ker.card_addSubgroup_dvd_card
    obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hp).mp hdiv
    have : Fact p.Prime := ⟨hp⟩
    have es : p ^ e ∣ Nat.card S := he ▸ AddSubgroup.card_dvd_of_injective j inj
    rw [he, Nat.pow_lt_pow_iff_right hp.one_lt, Nat.lt_succ_iff]
    exact (padicValNat_dvd_iff_le Nat.card_pos.ne').mp es
  obtain ⟨w,hw⟩ := fib.divide (pow_ne_zero d hp.ne_zero) x
  let z : U := ⟨w,by
    change (p ^ (m+d)) • w = 0
    rw [pow_add,mul_smul,hw,hx]⟩
  obtain ⟨y,hy⟩ := finite_lang hp card D bound z
  exact ⟨y.val,(congrArg Subtype.val hy).trans hw,y.property⟩
end Torsion

#print axioms card_cokernel
#print axioms finite_lang
#print axioms torsion_lang
end ECPoints.Local.Points
