import Selmer.DivisibleCharacterRat
import Mathlib.Data.Int.GCD

/-!
# The p-primary character target

For a prime p the subgroup of ℚ/ℤ killed by powers of p is the Prüfer
group. Divisibility of the primary subgroup follows by separating off a
common divisor with p at each step, so the proof works for composite p
as well. The finite torsion bound is inherited from ℚ/ℤ.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Duality

variable {T : Type*} [AddCommGroup T]

theorem TorsionBound.subgroup (h : TorsionBound T) (H : AddSubgroup T) :
    TorsionBound H := by
  intro n hn
  obtain ⟨fin,bound⟩ := h n hn
  let f : {x : H // n • x = 0} → {t : T // n • t = 0} :=
    fun x => ⟨x.val.val,congrArg Subtype.val x.property⟩
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (Subtype.ext (congrArg (fun z : {t : T // n • t = 0} => z.val) e))
  exact ⟨Finite.of_injective _ inj,(Nat.card_le_card_of_injective _ inj).trans bound⟩

def primary (T : Type*) [AddCommGroup T] (p : ℕ) : AddSubgroup T where
  carrier := {t | ∃ a : ℕ, (p ^ a) • t = 0}
  zero_mem' := ⟨0,smul_zero _⟩
  neg_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨a,by rw [smul_neg,ha,neg_zero]⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a + b,?_⟩
    rw [pow_add,smul_add,mul_smul,mul_smul,smul_comm (p ^ a) (p ^ b) x,
      ha,hb,smul_zero,smul_zero,add_zero]

/-- Bézout division on the subgroup killed by m. -/
private theorem coprime_division {m n : ℕ} (h : n.Coprime m) (x : T) (hx : m • x = 0) :
    n • (Nat.gcdA n m • x) = x := by
  have e := Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one,Int.natCast_one] at e
  have a := congrArg (fun z : ℤ => z • x) e
  change (1 : ℤ) • x = ((n : ℤ) * Nat.gcdA n m + (m : ℤ) * Nat.gcdB n m) • x at a
  rw [one_smul,add_smul,mul_smul,mul_smul,natCast_zsmul,natCast_zsmul,
    smul_comm m (Nat.gcdB n m),hx,smul_zero,add_zero] at a
  exact a.symm

theorem Divisible.primary (div : Divisible T) (p : ℕ) :
    Divisible (Selmer.Duality.primary T p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn x
    obtain ⟨a,ha⟩ := x.property
    by_cases cop : n.Coprime p
    · refine ⟨Nat.gcdA n (p ^ a) • x,?_⟩
      exact Subtype.ext (coprime_division (cop.pow_right a) x.val ha)
    · let d := n.gcd p
      have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
      have gt : 1 < d :=
        Nat.lt_of_le_of_ne hd (fun h => cop (Nat.coprime_iff_gcd_eq_one.mpr h.symm))
      have dn : d ∣ n := Nat.gcd_dvd_left _ _
      obtain ⟨y,hy⟩ := div d hd x.val
      change d • y = x.val at hy
      have hy' : y ∈ Selmer.Duality.primary T p := by
        obtain ⟨k,hk⟩ : d ∣ p := Nat.gcd_dvd_right _ _
        refine ⟨a + 1,?_⟩
        rw [pow_succ,mul_smul,show p • y = k • x.val by
          rw [← hy,smul_smul,mul_comm,← hk],smul_comm,ha,smul_zero]
      obtain ⟨z,hz⟩ := ih (n / d) (Nat.div_lt_self hn gt)
        (Nat.div_pos (Nat.le_of_dvd hn dn) hd) ⟨y,hy'⟩
      refine ⟨z,?_⟩
      change n • z = x
      change (n / d) • z = _ at hz
      rw [← Nat.mul_div_cancel' dn,mul_smul,hz]
      exact Subtype.ext hy

/-- Rational model of the Prüfer p-group when p is prime. -/
abbrev Pruefer (p : ℕ) := ↥(primary RatModInt p)

namespace Pruefer

theorem divisible (p : ℕ) : Divisible (Pruefer p) :=
  RatModInt.divisible.primary p

theorem extends_group (p : ℕ) (A : Type*) [AddCommGroup A] : Extends A (Pruefer p) :=
  (divisible p).extends_group A

theorem torsionBound (p : ℕ) : TorsionBound (Pruefer p) :=
  RatModInt.torsionBound.subgroup (primary RatModInt p)

theorem exists_detects (p : ℕ) {S : Type*} [CommRing S] [Finite S]
    {s : S} (ne : s ≠ 0) (soc : ∀ x : S, x ≠ 0 → x ∣ s)
    (kill : ∃ a : ℕ, (p ^ a) • s = 0) :
    ∃ χ : S →+ Pruefer p, Detects χ := by
  apply (divisible p).exists_detects ne soc
  intro n hn ord
  obtain ⟨a,ha⟩ := kill
  have dn : n ∣ p ^ a :=
    Int.natCast_dvd_natCast.mp ((ord _).mp (by rw [natCast_zsmul,ha]))
  obtain ⟨nz,hz⟩ := RatModInt.unit_fraction hn
  have mem : RatModInt.proj (1 / (n : ℚ)) ∈ primary RatModInt p := by
    obtain ⟨k,hk⟩ := dn
    exact ⟨a,by rw [hk,mul_comm,mul_smul,hz,smul_zero]⟩
  exact ⟨⟨_,mem⟩,fun h => nz (congrArg Subtype.val h),Subtype.ext hz⟩

/-- In a finite ring a nonunit has nonzero annihilator. Hence p kills
the common socle element whenever p is not invertible. -/
theorem exists_detects_of_nonunit (p : ℕ) {S : Type*} [CommRing S] [Finite S]
    {s : S} (ne : s ≠ 0) (soc : ∀ x : S, x ≠ 0 → x ∣ s)
    (hp : ¬ IsUnit (p : S)) : ∃ χ : S →+ Pruefer p, Detects χ := by
  have h : ¬ Function.Injective (fun x : S => (p : S) * x) := by
    intro inj
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj 1
    exact hp (isUnit_of_mul_eq_one _ x hx)
  obtain ⟨x,y,e,hxy⟩ := Function.not_injective_iff.mp h
  change (p : S) * x = (p : S) * y at e
  obtain ⟨z,hz⟩ := soc (x-y) (sub_ne_zero.mpr hxy)
  apply exists_detects p ne soc
  exact ⟨1,by rw [pow_one,nsmul_eq_mul,hz,← mul_assoc,mul_sub,e,sub_self,zero_mul]⟩

/-- In particular the socle element need not be supplied for a finite chain ring. -/
theorem exists_detects_of_chain (p : ℕ) {S : Type*} [CommRing S] [Finite S]
    (chain : ∀ x y : S, x ∣ y ∨ y ∣ x) (hp : ¬ IsUnit (p : S)) :
    ∃ χ : S →+ Pruefer p, Detects χ := by
  classical
  letI := Fintype.ofFinite S
  have one : (1 : S) ≠ 0 := by
    intro h
    exact hp (isUnit_iff_dvd_one.mpr (h.symm ▸ dvd_zero _))
  have aux (l : Finset S) : ∃ s : S, s ≠ 0 ∧ ∀ x ∈ l, x ≠ 0 → x ∣ s := by
    induction l using Finset.induction_on with
    | empty => exact ⟨1,one,by simp⟩
    | @insert a l _ ih =>
      obtain ⟨s,hs,d⟩ := ih
      by_cases h : a = 0 ∨ a ∣ s
      · refine ⟨s,hs,fun x hx nx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl|mem
        · exact h.resolve_left nx
        · exact d x mem nx
      · obtain ⟨na,nd⟩ := not_or.mp h
        refine ⟨a,na,fun x hx nx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl|mem
        · exact dvd_rfl
        · exact dvd_trans (d x mem nx) ((chain a s).resolve_left nd)
  obtain ⟨s,ns,d⟩ := aux Finset.univ
  exact exists_detects_of_nonunit p ns (fun x => d x (Finset.mem_univ _)) hp

end Pruefer
end Selmer.Duality

#print axioms Selmer.Duality.TorsionBound.subgroup
#print axioms Selmer.Duality.Divisible.primary
#print axioms Selmer.Duality.Pruefer.extends_group
#print axioms Selmer.Duality.Pruefer.torsionBound
#print axioms Selmer.Duality.Pruefer.exists_detects
#print axioms Selmer.Duality.Pruefer.exists_detects_of_nonunit
#print axioms Selmer.Duality.Pruefer.exists_detects_of_chain
