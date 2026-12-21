import Selmer.SwitchPrefix
import Selmer.Pairing

/-!
# A signed switch in one dual-number direction

One generator contributes ε. The other generators may retain arbitrary
square-zero constant parts, so their full product multiplies the signed
first variation.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open DualNumber TrivSqZeroExt

variable {R ι : Type*} [CommRing R] {p : ℕ} [NeZero p]

/-- Reading an inverse switch in a coefficient ring killed by p. -/
theorem val_inverse (hp : (p : R) = 0) {a b : Fin p} (inv : a = -b) :
    (a.val : R) = -(b.val : R) := by
  have hz : (a.val + b.val) % p = 0 := by
    rw [← Fin.val_add,inv,neg_add_cancel,Fin.val_zero]
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hz
  rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,hk,Nat.cast_mul,hp,zero_mul]

variable [Fintype ι] (t : ι → R[ε]) (square : ∀ i, t i ^ 2 = 0)
  (hp : (p : R[ε]) = 0) (h : ι) (eps : t h = ε) (other : ∀ i, i ≠ h → (t i).snd = 0)

include eps other in
theorem prefix_snd (g : Switches ι p) :
    («prefix» t square hp g).snd = (g.toAdd h).val • («prefix» t square hp g).fst := by
  classical
  let a : ι → R[ε] := fun i => 1 + (g.toAdd i).val • t i
  let u := ∏ i ∈ Finset.univ.erase h, a i
  have hu : u.snd = 0 := by
    refine Finset.prod_induction a (fun x => x.snd = 0) ?_ (by simp) ?_
    · intro x y hx hy
      rw [DualNumber.snd_mul,hx,hy,mul_zero,zero_mul,zero_add]
    · intro i hi
      simp [a,other i (Finset.mem_erase.mp hi).1]
  have e : «prefix» t square hp g = a h * u :=
    (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ h)).symm
  rw [e,DualNumber.snd_mul,fst_mul,hu]
  simp [a,eps,nsmul_eq_mul]

include eps other in
/-- With ν_h = -ψ_h the coefficient of ε is minus the exponent
of ψ_h times the value of the character in the constant ring. -/
theorem prefix_signed (g : Switches ι p) (η : Fin p) (inv : g.toAdd h = -η) :
    («prefix» t square hp g).snd = -(η.val : R) * («prefix» t square hp g).fst := by
  have hr : (p : R) = 0 := by
    simpa only [fst_natCast,fst_zero] using congrArg fst hp
  rw [prefix_snd t square hp h eps other,nsmul_eq_mul,val_inverse hr inv]

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.val_inverse
#print axioms Selmer.SwitchRing.prefix_snd
#print axioms Selmer.SwitchRing.prefix_signed
