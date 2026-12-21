import Selmer.CycloRamification
import Selmer.SwitchRingVector

/-!
# The cyclic scalar map and the switch algebra

At m = (p−1)n the integer scalar ring is exactly ℤ/pⁿ. Its inclusion
in the cyclotomic quotient and in the switch algebra is constructed
here. The residual and involution tests are on these actual quotient
rings.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclo
open SwitchRing

section Integers
variable {B : Type*} [CommRing B] {n : ℕ}

private theorem cast_mod (z : (n : B) = 0) (a : ℕ) : (↑(a % n) : B) = a := by
  have e := congrArg (Nat.cast : ℕ → B) (Nat.mod_add_div a n)
  rwa [Nat.cast_add,Nat.cast_mul,z,zero_mul,add_zero] at e

private def castFin {d : ℕ} (z : (↑(d+1) : B) = 0) : Fin (d+1) →+* B where
  toFun i := i.val
  map_zero' := Nat.cast_zero
  map_one' := (cast_mod z 1).trans Nat.cast_one
  map_mul' x y := (cast_mod z (x.val * y.val)).trans (Nat.cast_mul _ _)
  map_add' x y := (cast_mod z (x.val + y.val)).trans (Nat.cast_add _ _)

/-- The canonical scalar homomorphism at every positive modulus killing B. -/
def castMod (hn : 0 < n) (z : (n : B) = 0) : ZMod n →+* B := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => exact castFin z

theorem castMod_injective (hn : 0 < n) (z : (n : B) = 0)
    (div : ∀ a : ℕ, (a : B) = 0 → n ∣ a) : Function.Injective (castMod hn z) := by
  apply (injective_iff_map_eq_zero _).mpr
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    intro x hx
    change Fin (n+1) at x
    change (x.val : B) = 0 at hx
    exact Fin.ext (show x.val = 0 from by
      by_contra h
      exact (Nat.not_le_of_lt x.isLt) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (div _ hx)))

end Integers

namespace Data
variable {J k : Type*} [CommRing J] [StarRing J] [Field k] {p : ℕ}
  (A : Data J k p) (hp : Irreducible p)

include A hp in
theorem cancel_prime {x y : J} (eq : (p : J) * x = p * y) : x = y := by
  obtain ⟨c,hc⟩ := (A.ramification hp).dvd'
  apply A.cancel (p-1)
  rw [hc,mul_comm (p : J),mul_assoc,mul_assoc,eq]

include A hp in
theorem prime_dvd_cast (n a : ℕ) : (p : J) ^ n ∣ (a : J) ↔ p ^ n ∣ a := by
  constructor
  · induction n generalizing a with
    | zero => rw [pow_zero]; exact fun _ => one_dvd _
    | succ n ih =>
      rintro ⟨b,hb⟩
      rw [pow_succ',mul_assoc] at hb
      have h : p ∣ a := (cast_zero_iff hp A.char a).mp (by
        rw [← map_natCast A.ρ,hb,map_mul,map_natCast,A.char,zero_mul])
      obtain ⟨c,rfl⟩ := h
      rw [Nat.cast_mul] at hb
      obtain ⟨d,hd⟩ := ih c ⟨b,A.cancel_prime hp hb⟩
      exact ⟨d,by rw [pow_succ',mul_assoc,hd]⟩
  · rintro ⟨b,rfl⟩
    rw [Nat.cast_mul,Nat.cast_pow]
    exact dvd_mul_right _ _

include hp in
theorem scalar_zero (n a : ℕ) : (a : A.R ((p-1)*n)) = 0 ↔ p ^ n ∣ a := by
  rw [← map_natCast (A.fJ ((p-1)*n)),A.ker_p hp,A.prime_dvd_cast hp]

def scalar (n : ℕ) : ZMod (p ^ n) →+* A.R ((p-1)*n) :=
  castMod (Nat.pow_pos (Nat.pos_of_ne_zero hp.ne_zero)) ((A.scalar_zero hp n _).mpr dvd_rfl)

theorem scalar_injective (n : ℕ) : Function.Injective (A.scalar hp n) :=
  castMod_injective _ _ (fun a => (A.scalar_zero hp n a).mp)

variable [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]

def switchScalar (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ZMod (p ^ n) →+* GroupRing (A.R ((p-1)*n)) (Switches ι p) :=
  (SwitchRing.scalar (Switches ι p)).comp (A.scalar hp n)

theorem switchScalar_injective (n : ℕ) : Function.Injective (A.switchScalar hp ι n) := by
  intro x y h
  apply A.scalar_injective hp n
  have e := congrArg (eval (1 : Switches ι p →* A.R ((p-1)*n))) h
  simpa only [switchScalar,RingHom.comp_apply,eval_scalar] using e

include hp in
theorem specialize_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (specialize (ι := ι) (A.reduced_root m)) := by
  intro x y h
  funext i
  apply A.distinct hp hm
  exact (specialize_generator _ x i).symm.trans
    ((DFunLike.congr_fun h (generator _ p i)).trans (specialize_generator _ y i))

include hp in
theorem switches_nil [Finite k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 0 < m) :
    RingHom.ker (SwitchRing.residue (Switches ι p) (A.residue hm)) ^
      Nat.card (GroupRing (A.R m) (Switches ι p)) = ⊥ :=
  switches_nilpotent hp A.char ι (A.residue_onto hm) (A.nilpotent hm)

include hp in
theorem switches_fix [Finite k] (size : Nat.card k = p)
    {m : ℕ} (hm : 0 < m) (x : GroupRing (A.R m) (Switches ι p)) :
    SwitchRing.residue (Switches ι p) (A.residue hm) (star x) =
      SwitchRing.residue (Switches ι p) (A.residue hm) x :=
  SwitchRing.residue_star (A.prime_star hp size hm) x

end Data
end Selmer.Cyclo

#print axioms Selmer.Cyclo.castMod_injective
#print axioms Selmer.Cyclo.Data.prime_dvd_cast
#print axioms Selmer.Cyclo.Data.scalar_zero
#print axioms Selmer.Cyclo.Data.scalar_injective
#print axioms Selmer.Cyclo.Data.switchScalar_injective
#print axioms Selmer.Cyclo.Data.specialize_injective
#print axioms Selmer.Cyclo.Data.switches_nil
#print axioms Selmer.Cyclo.Data.switches_fix
