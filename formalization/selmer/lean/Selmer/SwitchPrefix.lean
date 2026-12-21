import Selmer.SwitchMatrix

/-!
# Switch characters with square-zero coordinates

Each chosen direction has square zero in C. Products between distinct
directions are retained, so the same formula evaluates several directions
at once. The construction uses only the equality p = 0 in C.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Multiplicative

variable {C : Type*} [CommRing C] {p : ℕ}

private theorem prefix_mod (hp : (p : C) = 0) (n : ℕ) (x : C) :
    (n % p) • x = n • x := by
  have h : ((n % p : ℕ) : C) = (n : C) := by
    calc
      _ = ((n % p + p * (n / p) : ℕ) : C) := by
        rw [Nat.cast_add,Nat.cast_mul,hp,zero_mul,add_zero]
      _ = _ := by rw [Nat.mod_add_div]
  rw [nsmul_eq_mul,nsmul_eq_mul,h]

private theorem prefix_cross {x : C} (sq : x ^ 2 = 0) (a b : ℕ) :
    (a • x) * (b • x) = 0 := by
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_mul_mul_comm,← pow_two,sq,mul_zero]

variable [NeZero p] {ι : Type*} [Fintype ι] (t : ι → C)
  (square : ∀ i, t i ^ 2 = 0) (hp : (p : C) = 0)

/-- Evaluate the i-th switch at 1 + t i. -/
def «prefix» : Switches ι p →* C where
  toFun g := ∏ i, (1 + (g.toAdd i).val • t i)
  map_one' := by simp
  map_mul' g h := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [toAdd_mul,Pi.add_apply,Fin.val_add,prefix_mod hp,add_smul]
    rw [add_mul,one_mul,mul_add,mul_one,prefix_cross (square i),add_zero]
    abel

theorem prefix_apply (g : Switches ι p) :
    «prefix» t square hp g = ∏ i, (1 + (g.toAdd i).val • t i) := rfl

@[simp] theorem prefix_gen [DecidableEq ι] (i : ι) :
    «prefix» t square hp (ofAdd (Pi.single i 1)) = 1 + t i := by
  change (∏ j, (1 + ((Pi.single i (1 : Fin p) : ι → Fin p) j).val • t j)) = _
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,Fin.val_one',prefix_mod hp,one_smul]
  · intro j _ hj
    simp [hj]

/-- Reduction kills all nonconstant factors of the character. -/
theorem prefix_residue {k : Type*} [CommRing k] (ρ : C →+* k)
    (kill : ∀ i, ρ (t i) = 0) (g : Switches ι p) :
    ρ («prefix» t square hp g) = 1 := by
  rw [prefix_apply,map_prod]
  simp only [map_add,map_one,map_nsmul,kill,smul_zero,add_zero,Finset.prod_const_one]

variable [StarRing C] (starneg : ∀ i, star (t i) = -t i)

include starneg in
theorem prefix_unitary (g : Switches ι p) :
    «prefix» t square hp g * star («prefix» t square hp g) = 1 := by
  rw [prefix_apply,star_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  have h (n : ℕ) : star (n • t i) = -(n • t i) := by
    rw [nsmul_eq_mul,star_mul,star_natCast,starneg,neg_mul,mul_comm]
  rw [star_add,star_one,h,add_mul,one_mul,mul_add,mul_one,mul_neg,
    prefix_cross (square i),neg_zero,add_zero,add_assoc,neg_add_cancel,add_zero]

include starneg in
theorem prefix_star (g : Switches ι p) :
    «prefix» t square hp g⁻¹ = star («prefix» t square hp g) := by
  let χ := «prefix» t square hp
  have h : χ g⁻¹ * χ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  change χ g⁻¹ = star (χ g)
  calc
    _ = χ g⁻¹ * (χ g * star (χ g)) := by
      rw [show χ g * star (χ g) = 1 from prefix_unitary t square hp starneg g,mul_one]
    _ = _ := by rw [← mul_assoc,h,one_mul]

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.prefix
#print axioms Selmer.SwitchRing.prefix_apply
#print axioms Selmer.SwitchRing.prefix_gen
#print axioms Selmer.SwitchRing.prefix_residue
#print axioms Selmer.SwitchRing.prefix_unitary
#print axioms Selmer.SwitchRing.prefix_star
