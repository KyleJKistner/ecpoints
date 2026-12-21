import Selmer.SwitchRingLocal
import Mathlib.Data.ZMod.Defs

/-!
# Coordinate evaluation on the elementary abelian switch group

The coordinate labelled by i is sent to ζ raised to the representative
of e i modulo p. The root ζ need not have exact order p after reduction.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Multiplicative

/-- A product of copies of the cyclic group of order p. -/
abbrev Switches (ι : Type*) (p : ℕ) := Multiplicative (ι → Fin p)

variable {p : ℕ} [NeZero p] {ι : Type*}

theorem switches_pow (g : Switches ι p) : g ^ p = 1 := by
  apply toAdd.injective
  rw [toAdd_pow,toAdd_one]
  funext i
  have h : (p : Fin p) = 0 := by
    rw [Fin.ext_iff,Fin.val_natCast,Nat.mod_self,Fin.val_zero]
  rw [Pi.smul_apply,nsmul_eq_mul,h,zero_mul,Pi.zero_apply]

theorem switches_p_group (g : Switches ι p) : ∃ e : ℕ, g ^ (p ^ e) = 1 :=
  ⟨1,by rw [pow_one,switches_pow]⟩

variable {R : Type*} [CommRing R] {ζ : R} (root : ζ ^ p = 1)

omit [NeZero p] in
include root in
private theorem power_mod (n : ℕ) : ζ ^ (n % p) = ζ ^ n := by
  calc
    _ = ζ ^ (n % p + p * (n / p)) := by rw [pow_add,pow_mul,root,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

variable [Fintype ι] [DecidableEq ι]

instance switchesFintype : Fintype (Switches ι p) :=
  Fintype.ofEquiv (ι → Fin p) ofAdd

/-- A vector of exponents gives a character via the dot product mod p. -/
def character (e : ι → Fin p) : Switches ι p →* R where
  toFun g := ζ ^ (∑ i, g.toAdd i * e i).val
  map_one' := by simp
  map_mul' g h := by
    simp only [toAdd_mul,Pi.add_apply,add_mul,Finset.sum_add_distrib,Fin.val_add]
    rw [power_mod root,pow_add]

/-- The standard group elements as elements of the group algebra. -/
def generator (R : Type*) [CommRing R] (p : ℕ) [NeZero p] (i : ι) :
    GroupRing R (Switches ι p) := gen R (ofAdd (Pi.single i 1))

/-- Evaluation at the switch vector e. -/
def specialize (e : ι → Fin p) : GroupRing R (Switches ι p) →+* R :=
  eval (character root e)

variable (e : ι → Fin p)

@[simp] theorem specialize_generator (i : ι) :
    specialize root e (generator R p i) = ζ ^ (e i).val := by
  rw [specialize,generator,eval_gen]
  change ζ ^ (∑ j, (Pi.single i (1 : Fin p) : ι → Fin p) j * e j).val = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ hj; simp [hj]

theorem specialize_surjective : Function.Surjective (specialize root e) :=
  eval_surjective _

theorem specialize_star [StarRing R] (unitary : ζ * star ζ = 1)
    (x : GroupRing R (Switches ι p)) :
    specialize root e (star x) = star (specialize root e x) := by
  apply eval_star
  intro g
  let χ := character root e
  have h : χ g * χ g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have hs : χ g * star (χ g) = 1 := by
    change ζ ^ (∑ i, g.toAdd i * e i).val * star (ζ ^ (∑ i, g.toAdd i * e i).val) = 1
    rw [star_pow,← mul_pow,unitary,one_pow]
  change χ g⁻¹ = star (χ g)
  calc
    _ = χ g⁻¹ * (χ g * star (χ g)) := by rw [hs,mul_one]
    _ = _ := by rw [← mul_assoc,mul_comm _ (χ g),h,one_mul]

variable {k : Type*} [Field k] {ρ : R →+* k}
  (hp : Irreducible p) (hc : (p : k) = 0)

include hp hc in
theorem specialize_comp : ρ.comp (specialize root e) = residue (Switches ι p) ρ :=
  eval_comp hp switches_p_group hc _

include hp hc in
theorem switches_nilpotent [Finite R] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hρ : Function.Surjective ρ) {n : ℕ} (hn : RingHom.ker ρ ^ n = ⊥) :
    RingHom.ker (residue (Switches ι p) ρ) ^ Nat.card (GroupRing R (Switches ι p)) = ⊥ :=
  nilpotent hp switches_p_group hc hρ hn

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.switches_pow
#print axioms Selmer.SwitchRing.specialize_generator
#print axioms Selmer.SwitchRing.specialize_surjective
#print axioms Selmer.SwitchRing.specialize_star
#print axioms Selmer.SwitchRing.specialize_comp
#print axioms Selmer.SwitchRing.switches_nilpotent
