import Selmer.Duality
import Mathlib.LinearAlgebra.LinearPMap

/-!
# Extending additive characters

The subgroup of integer multiples of a new element that already have
assigned values determines a single division problem. Extending a maximal
partial homomorphism then gives a character on the entire ambient group.
For a ring whose nonzero ideals all contain the same nonzero socle element,
one prescribed character value suffices to detect all of them.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Duality

variable {A T : Type*} [AddCommGroup A] [AddCommGroup T]

/-- Divisibility as an abelian group, with no choice of division maps. -/
def Divisible (T : Type*) [AddCommGroup T] : Prop :=
  ∀ n : ℕ, 0 < n → Function.Surjective (fun t : T => n • t)

/-- The positive generator of a subgroup of the integers, or zero. -/
private theorem generator (I : Ideal ℤ) :
    ∃ n : ℕ, ∀ r : ℤ, r ∈ I ↔ (n : ℤ) ∣ r := by
  classical
  by_cases h : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ I
  · let n := Nat.find h
    have hn : 0 < n ∧ (n : ℤ) ∈ I := Nat.find_spec h
    refine ⟨n,fun r => ⟨fun hr => ?_,?_⟩⟩
    · have pos : (0 : ℤ) < n := Int.natCast_pos.mpr hn.1
      have nn := Int.emod_nonneg r pos.ne'
      rw [Int.dvd_iff_emod_eq_zero]
      by_contra ne
      have lt := (Int.toNat_lt nn).mpr (Int.emod_lt_of_pos r pos)
      refine Nat.find_min h lt ⟨?_,?_⟩
      · exact Nat.pos_of_ne_zero fun hz => ne (le_antisymm (Int.toNat_eq_zero.mp hz) nn)
      · rw [Int.toNat_of_nonneg nn,Int.emod_def]
        exact I.sub_mem hr (I.mul_mem_right _ hn.2)
    · rintro ⟨a,rfl⟩
      exact I.mul_mem_right a hn.2
  · refine ⟨0,fun r => ?_⟩
    rw [Nat.cast_zero,zero_dvd_iff]
    refine ⟨fun hr => ?_,fun e => e.symm ▸ I.zero_mem⟩
    by_contra ne
    apply h
    refine ⟨r.natAbs,Int.natAbs_pos.mpr ne,?_⟩
    rcases Int.natAbs_eq r with e|e
    · exact e ▸ hr
    · exact I.neg_mem_iff.mp (show -(r.natAbs : ℤ) ∈ I from e ▸ hr)

private theorem value_on_ideal (div : Divisible T) (I : Ideal ℤ) (f : I →ₗ[ℤ] T) :
    ∃ y : T, ∀ r : I, f r = r.val • y := by
  obtain ⟨n,hn⟩ := generator I
  let d : I := ⟨n,(hn _).mpr dvd_rfl⟩
  have ex : ∃ y : T, n • y = f d := by
    by_cases h : n = 0
    · have hz : d = 0 := Subtype.ext (show (n : ℤ) = 0 by rw [h,Nat.cast_zero])
      exact ⟨0, by rw [hz,map_zero,smul_zero]⟩
    · exact div n (Nat.pos_of_ne_zero h) (f d)
  obtain ⟨y,hy⟩ := ex
  refine ⟨y,fun r => ?_⟩
  obtain ⟨a,ha⟩ := (hn r.val).mp r.property
  have e : r = a • d := Subtype.ext (ha.trans (mul_comm _ _))
  rw [e,map_smul,← hy]
  change a • n • y = (a * (n : ℤ)) • y
  rw [mul_smul,Nat.cast_smul_eq_nsmul]

private theorem extend_one (div : Divisible T) (f : A →ₗ.[ℤ] T) (x : A) :
    ∃ g : A →ₗ.[ℤ] T, f ≤ g ∧ x ∈ g.domain := by
  let l := LinearMap.toSpanSingleton ℤ A x
  let I : Ideal ℤ := f.domain.comap l
  let a : I →ₗ[ℤ] f.domain := l.restrict (fun _ h => h)
  obtain ⟨y,hy⟩ := value_on_ideal div I (f.toFun.comp a)
  have eq (r : ℤ) (hr : r • x ∈ f.domain) : f ⟨r • x,hr⟩ = r • y := hy ⟨r,hr⟩
  have zero (r : ℤ) (hr : r • x = 0) : r • y = 0 := by
    rw [← eq r (hr.symm ▸ f.domain.zero_mem)]
    exact (congrArg f (Subtype.ext hr : (⟨_,_⟩ : f.domain) = 0)).trans f.map_zero
  let t := LinearPMap.mkSpanSingleton' x y zero
  have agree (u : f.domain) (v : t.domain) (e : u.val = v.val) : f u = t v := by
    obtain ⟨v,hv⟩ := v
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
    change u.val = r • x at e
    have hr : r • x ∈ f.domain := e ▸ u.property
    rw [show u = ⟨r • x,hr⟩ from Subtype.ext e,eq]
    exact (LinearPMap.mkSpanSingleton'_apply x y zero r _).symm
  exact ⟨f.sup t agree,f.left_le_sup t agree,
    (f.right_le_sup t agree).1 (Submodule.mem_span_singleton_self x)⟩

/-- Every character of an arbitrary subgroup extends to the whole group. -/
theorem Divisible.extends_group (div : Divisible T) (A : Type*) [AddCommGroup A] :
    Extends A T := by
  intro H ψ
  let f : A →ₗ.[ℤ] T := ⟨H.toIntSubmodule,ψ.toIntLinearMap⟩
  obtain ⟨g,le,maximal⟩ := zorn_le_nonempty₀ Set.univ (fun c _ hc _ _ =>
    ⟨LinearPMap.sSup c hc.directedOn,Set.mem_univ _,fun _ hu =>
      LinearPMap.le_sSup hc.directedOn hu⟩) f (Set.mem_univ f)
  have all (x : A) : x ∈ g.domain := by
    obtain ⟨k,hk,hx⟩ := extend_one div g x
    exact (maximal.eq_of_ge (Set.mem_univ _) hk) ▸ hx
  let i := (LinearMap.id : A →ₗ[ℤ] A).codRestrict g.domain all
  refine ⟨(g.toFun.comp i).toAddMonoidHom,fun x => ?_⟩
  exact (le.2 (x := x) (y := i x.val) rfl).symm

/-- Prescribe one value whenever it respects all integer relations. -/
theorem Divisible.prescribe (div : Divisible T) (x : A) (t : T)
    (rel : ∀ r : ℤ, r • x = 0 → r • t = 0) :
    ∃ χ : A →+ T, χ x = t := by
  let f := LinearPMap.mkSpanSingleton' x t rel
  obtain ⟨χ,hχ⟩ := div.extends_group A f.domain.toAddSubgroup f.toFun.toAddMonoidHom
  have mem : (1 : ℤ) • x ∈ f.domain := by
    rw [one_smul]
    exact Submodule.mem_span_singleton_self x
  have e : χ ((1 : ℤ) • x) = (1 : ℤ) • t :=
    (hχ ⟨_,mem⟩).trans (LinearPMap.mkSpanSingleton'_apply x t rel 1 mem)
  exact ⟨χ,by simpa only [one_smul] using e⟩

/-- The annihilator of a nonzero element of a finite abelian group
has a positive generator greater than one. -/
theorem finite_order [Finite A] {x : A} (hx : x ≠ 0) :
    ∃ n : ℕ, 1 < n ∧ ∀ r : ℤ, r • x = 0 ↔ (n : ℤ) ∣ r := by
  let l := LinearMap.toSpanSingleton ℤ A x
  obtain ⟨n,hn⟩ := generator (LinearMap.ker l)
  change ∀ r : ℤ, r • x = 0 ↔ (n : ℤ) ∣ r at hn
  have ne : n ≠ 0 := by
    intro h
    apply (Infinite.not_finite (α := ℤ))
    refine Finite.of_injective l ((injective_iff_map_eq_zero l).mpr fun r hr => ?_)
    have e := (hn r).mp hr
    simpa [h] using e
  refine ⟨n,Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero ne) ?_,hn⟩
  intro h
  apply hx
  have e := (hn n).mpr dvd_rfl
  simpa [← h] using e

variable {S : Type*} [CommRing S]

/-- For the chosen socle element it suffices to find any nonzero target
element killed by its order. Exact equality of orders is unnecessary. -/
theorem Divisible.detects_of_order (div : Divisible T)
    {s : S} (soc : ∀ x : S, x ≠ 0 → x ∣ s)
    {n : ℕ} (ord : ∀ r : ℤ, r • s = 0 ↔ (n : ℤ) ∣ r)
    {t : T} (ht : t ≠ 0) (kill : n • t = 0) :
    ∃ χ : S →+ T, χ s = t ∧ Detects χ := by
  have rel (r : ℤ) (hr : r • s = 0) : r • t = 0 := by
    obtain ⟨b,rfl⟩ := (ord r).mp hr
    rw [mul_comm,mul_smul,Nat.cast_smul_eq_nsmul,kill,smul_zero]
  obtain ⟨χ,hχ⟩ := div.prescribe s t rel
  exact ⟨χ,hχ,detects_of_socle (show χ s ≠ 0 by rw [hχ]; exact ht) soc⟩

theorem Divisible.exists_detects [Finite S] (div : Divisible T)
    {s : S} (ne : s ≠ 0) (soc : ∀ x : S, x ≠ 0 → x ∣ s)
    (tors : ∀ n : ℕ, 1 < n → (∀ r : ℤ, r • s = 0 ↔ (n : ℤ) ∣ r) →
      ∃ t : T, t ≠ 0 ∧ n • t = 0) : ∃ χ : S →+ T, Detects χ := by
  obtain ⟨n,hn,ord⟩ := finite_order ne
  obtain ⟨t,ht,kill⟩ := tors n hn ord
  obtain ⟨χ,_,hχ⟩ := div.detects_of_order soc ord ht kill
  exact ⟨χ,hχ⟩

end Selmer.Duality

#print axioms Selmer.Duality.Divisible.extends_group
#print axioms Selmer.Duality.Divisible.prescribe
#print axioms Selmer.Duality.finite_order
#print axioms Selmer.Duality.Divisible.detects_of_order
#print axioms Selmer.Duality.Divisible.exists_detects
