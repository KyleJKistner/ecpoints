import Selmer.AwayKummer
import Selmer.TowerBaseline

/-!
# Twisting the local geometric point group

The endomorphism 1 + φ acts on all geometric points, even though
completed coefficients act only on the primary subgroup. Evaluating
the same switch exponent on both actions produces an equivariant
embedding for each specialization.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Away
open SwitchRing Multiplicative

variable {A D ι : Type*} [AddCommGroup A] [Group D]
  {p : ℕ} [NeZero p] [Fintype ι] {φ : AddMonoid.End A}
  (root : (φ + 1) ^ p = 1) (e : ι → Fin p)

def operators : Switches ι p →* AddMonoid.End A where
  toFun g := (φ+1) ^ (∑ i, g.toAdd i * e i).val
  map_one' := by simp
  map_mul' g h := by
    have modpow (n : ℕ) : (φ+1) ^ (n % p) = (φ+1) ^ n := by
      calc
        _ = (φ+1) ^ (n % p + p * (n / p)) := by
          rw [pow_add,pow_mul,root,one_pow,mul_one]
        _ = _ := by rw [Nat.mod_add_div]
    simp only [toAdd_mul,Pi.add_apply,add_mul,Finset.sum_add_distrib,Fin.val_add]
    rw [modpow,pow_add]

theorem commute_operator (g : Switches ι p) (u : AddMonoid.End A)
    (h : ∀ x, φ (u x) = u (φ x)) (x : A) :
    operators root e g (u x) = u (operators root e g x) := by
  suffices aux : ∀ n : ℕ, ((φ+1)^n) (u x) = u (((φ+1)^n) x) from aux _
  intro n
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change φ (((φ+1)^n) (u x)) + ((φ+1)^n) (u x) =
      u (φ (((φ+1)^n) x) + ((φ+1)^n) x)
    rw [ih,h,map_add]

variable (ν : D →* Switches ι p) (M : D →* AddMonoid.End A)
  (comm : ∀ g a, φ (M g a) = M g (φ a))

def twist : D →* AddMonoid.End A where
  toFun g := operators root e (ν g) * M g
  map_one' := by rw [map_one,map_one,map_one,mul_one]
  map_mul' g h := by
    rw [map_mul,map_mul,map_mul]
    apply AddMonoidHom.ext
    intro x
    exact congrArg (operators root e (ν g)) (commute_operator root e (ν h) (M g) (comm g) (M h x))

theorem twist_commute (g : D) (a : A) :
    φ (twist root e ν M comm g a) = twist root e ν M comm g (φ a) := by
  change φ (operators root e (ν g) (M g a)) = operators root e (ν g) (M g (φ a))
  rw [← comm,commute_operator root e (ν g) φ (fun _ => rfl)]

theorem twist_finite (finite : ∀ a, (Set.range fun g => M g a).Finite) (a : A) :
    (Set.range fun g => twist root e ν M comm g a).Finite := by
  let V := Set.range fun g => M g a
  letI : Finite V := (finite a).to_subtype
  let f : Fin p × V → A := fun z => ((φ+1)^z.1.val) z.2.val
  apply (Set.finite_range f).subset
  rintro _ ⟨g,rfl⟩
  exact ⟨(∑ i, (ν g).toAdd i * e i,⟨M g a,g,rfl⟩),rfl⟩

theorem twist_ker (g : D) (hg : ν g = 1) : twist root e ν M comm g = M g := by
  change operators root e (ν g) * M g = M g
  rw [hg,map_one,one_mul]

variable {J Y : Type*} [CommRing J] [AddCommGroup Y] [Module J Y] {u π : J}
  (h : u ^ p = 1) (diff : u - 1 = π) (i : Y →+ A)
  (scalar : ∀ y, i (π • y) = φ (i y))

include diff scalar in
theorem operator_scalar (g : Switches ι p) (y : Y) :
    i (character h e g • y) = operators root e g (i y) := by
  suffices aux : ∀ n : ℕ, i (u ^ n • y) = ((φ+1)^n) (i y) from aux _
  intro n
  induction n with
  | zero => rw [pow_zero,one_smul,pow_zero]; rfl
  | succ n ih =>
    have eq (z : Y) : i (u • z) = φ (i z) + i z := by
      rw [← scalar,← map_add,← diff,sub_smul,one_smul,sub_add_cancel]
    rw [pow_succ',mul_smul,eq,ih,pow_succ']
    rfl

end Selmer.KummerPreimage.Away

#print axioms Selmer.KummerPreimage.Away.twist
#print axioms Selmer.KummerPreimage.Away.twist_commute
#print axioms Selmer.KummerPreimage.Away.twist_finite
#print axioms Selmer.KummerPreimage.Away.operator_scalar
