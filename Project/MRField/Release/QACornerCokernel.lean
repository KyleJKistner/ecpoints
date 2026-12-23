import MRField.EndoBound
import MRField.Level
import Mathlib.GroupTheory.Torsion

/-! # Frobenius difference on a divisible primary group

On each finite invariant level the cokernel has the same order as
the kernel. The uniform kernel bound therefore kills every cokernel
by a common p-power. Divide first, then choose the finite level.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace QACorner
open MRField
variable {M : Type} [AddCommGroup M] {p : ℕ} [hp : Fact p.Prime]

theorem finite_power [Finite M] {x : M} {r k : ℕ} (h : p^r • x = 0)
    (size : Nat.card M ≤ k) : p^k • x = 0 := by
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp.out).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
  have le : j ≤ k :=
    (show j ≤ p^j from (Nat.lt_pow_self hp.out.one_lt).le).trans
      ((le_of_eq hj.symm).trans (addOrderOf_le_card.trans size))
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (hj.symm ▸ pow_dvd_pow p le)

theorem onto_of_finite_kernel (D : AddMonoid.End M) (f : M →+ M)
    (div : ∀ k : ℕ, Function.Surjective (fun x : M => p^k • x))
    (torsion : ∀ x : M, ∃ n : ℕ, p^n • x = 0)
    (fin : ∀ n, Finite (level D n)) (ex : ∀ x, ∃ n : ℕ, (D^n) x = 0)
    (commute : ∀ x, f (D x) = D (f x)) (small : Finite f.ker) :
    Function.Surjective f := by
  intro y
  let k := Nat.card f.ker
  obtain ⟨u,hu⟩ := div k y
  obtain ⟨n,hn⟩ := ex u
  obtain ⟨r,hr⟩ := torsion u
  let L := level D n
  let : Finite L := fin n
  let a : L := ⟨u,hn⟩
  let d : L →+ L := level.map n f commute
  have bound : Nat.card (L ⧸ d.range) ≤ k := by
    rw [Isogeny.coker_card]
    exact Nat.card_le_card_of_injective
      (fun x : d.ker => (⟨x.val.val,congrArg Subtype.val (show d x.val = 0 from x.property)⟩ : f.ker))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : f.ker => z.val) h)))
  have eq : p^r • a = 0 := Subtype.ext hr
  have c : p^r • QuotientAddGroup.mk' d.range a = 0 := by rw [← map_nsmul,eq,map_zero]
  have z := finite_power c bound
  rw [← map_nsmul] at z
  have mem : p^k • a ∈ d.range := (QuotientAddGroup.eq_zero_iff _).mp z
  obtain ⟨v,hv⟩ := mem
  exact ⟨v.val,(congrArg Subtype.val hv).trans hu⟩

omit hp in
theorem divide_primary (div : ∀ n : ℕ, Function.Surjective (fun x : M => p^n • x))
    (k : ℕ) : Function.Surjective (fun x : AddCommGroup.primaryComponent M p => p^k • x) := by
  intro x
  obtain ⟨u,eq⟩ := div k x.val
  change p^k • u = x.val at eq
  obtain ⟨n,hn⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  have mem : u ∈ AddCommGroup.primaryComponent M p :=
    AddCommGroup.mem_primaryComponent.mpr ⟨n+k,by rw [pow_add,mul_smul,eq,hn]⟩
  exact ⟨⟨u,mem⟩,Subtype.ext eq⟩

end QACorner
#print axioms QACorner.finite_power
#print axioms QACorner.onto_of_finite_kernel
#print axioms QACorner.divide_primary
