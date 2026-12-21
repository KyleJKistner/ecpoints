import Bridge.CharacterGeneration

/-!
# Detecting a bounded exponent by all additive characters

A p-primary group and its character group have the same p-power
annihilators. For any cyclotomic scalar action on the latter, a
uniformizer bound therefore implies a bound on the original group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ECPoints.Global.Characters
open Selmer.Duality ECPoints.PrimePowerSwitch

variable (p : ℕ) [hp : Fact p.Prime] {A : Type*} [AddCommGroup A]
local notation "T" => SAV.Selmer.QpZp p

theorem detected {x : A} {n : ℕ} (hx : p ^ n • x = 0)
    (h : ∀ f : A →+ T, f x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa only [pow_zero,one_smul] using hx
  | succ n ih =>
    rw [pow_succ,mul_smul] at hx
    have kill : p • x = 0 := ih hx (fun f => by rw [map_nsmul,h f,smul_zero])
    by_contra ne
    obtain ⟨g,hg⟩ := separates p ne kill
    have hg' := h ((prueferEquiv p).symm.toAddMonoidHom.comp g)
    apply hg
    exact (prueferEquiv p).symm.injective (hg'.trans (map_zero _).symm)

theorem detects_powers (prim : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0) (r : ℕ) :
    (∀ f : A →+ T, p ^ r • f = 0) ↔ ∀ x : A, p ^ r • x = 0 := by
  constructor
  · intro h x
    obtain ⟨n,hn⟩ := prim (p ^ r • x)
    apply detected p hn
    intro f
    rw [map_nsmul]
    exact DFunLike.congr_fun (h f) x
  · intro h f
    exact DFunLike.ext _ _ fun x => by
      change p ^ r • f x = 0
      rw [← map_nsmul,h x,map_zero]

theorem detected_bound (prim : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0)
    {a : ℕ} (K : Coef.Model p (p ^ (a+1))) [Module K.A (A →+ SAV.Selmer.QpZp p)]
    {r : ℕ} (h : ∀ f : A →+ T, K.C.π ^ r • f = 0) :
    ∀ x : A, p ^ r • x = 0 := by
  refine (detects_powers p prim r).mp (fun f => ?_)
  have hd : K.C.π ∣ (p : K.A) := (K.C.kernel _).mp (by rw [map_natCast,ZMod.natCast_self])
  rw [← Nat.cast_smul_eq_nsmul K.A,Nat.cast_pow]
  exact kill_dvd (pow_dvd_pow_of_dvd hd _) (h f)

end ECPoints.Global.Characters

#print axioms ECPoints.Global.Characters.detected_bound
