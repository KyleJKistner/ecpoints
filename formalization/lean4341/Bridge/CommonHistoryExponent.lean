import Bridge.CommonHistoryHeader
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Exponent of the kernel of a degree-two cochain recording

On the kernel of the action and multiplier, raising to the p-th
power kills both recorded coordinates in odd characteristic.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

namespace ECPoints.Conductor.HaarFinite.HistoryExponent
open Selmer Selmer.Primitive Selmer.Translation Matrix

variable {p : Nat.Primes} {R W U ι : Type*} [CommRing R] [StarRing R]
    [AddCommGroup W] [Module R W] [Group U] {f : Form R W}
    (c : Translation.Cochain f U ι)

theorem x_power (u : U) (n : ℕ) : c.x (u^n) = (n:R) • c.x u := by
  induction n with
  | zero => rw [pow_zero,c.x_one,Nat.cast_zero,zero_smul]
  | succ n ih => rw [pow_succ,c.x_mul,ih,Nat.cast_succ,add_smul,one_smul]

theorem b_power (u : U) (n : ℕ) (i j : ι) :
    c.b (u^n) i j = n * c.b u i j - (n.choose 2 : R) * f.pair (c.x u i) (c.x u j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,c.b_mul,ih,x_power,Pi.smul_apply,f.smul,
      Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    simp only [Nat.cast_add]
    ring

theorem kill_power (odd : 2 < p.val) (hp : (p.val : R) = 0) (u : U) :
    c.x (u^p.val) = 0 ∧ c.b (u^p.val) = 0 := by
  obtain ⟨m,hm⟩ := p.property.dvd_choose_self (by decide) odd
  refine ⟨by rw [x_power,hp,zero_smul],?_⟩
  ext i j
  rw [b_power,hm,Nat.cast_mul,hp,zero_mul,zero_mul,zero_mul,sub_zero]
  rfl

variable {G Γ : Type*} [Group G] [Group Γ] {z : Frobenius.Cochain f Γ ι} (m : Recording z G)

theorem recording_power (odd : 2 < p.val) (hp : (p.val : R) = 0)
    (g : Γ) (h : m.ρ g = 1) : m.π g ^ p.val = 1 := by
  let c := z.restrict m.ρ.ker.subtype
    (fun u => (m.action u.val 1 ((MonoidHom.mem_ker.mp u.property).trans
      (map_one m.ρ).symm)).trans (map_one _))
    (fun u => (m.scalar u.val 1 ((MonoidHom.mem_ker.mp u.property).trans
      (map_one m.ρ).symm)).trans (map_one _))
  have he := kill_power c odd hp ⟨g,h⟩
  rw [← map_pow,← map_one m.π]
  apply (m.eq_iff _ _).mpr
  refine ⟨by rw [map_pow,h,one_pow,map_one],?_,?_⟩
  · exact he.1.trans c.x_one.symm
  · exact he.2.trans c.b_one.symm

end ECPoints.Conductor.HaarFinite.HistoryExponent

#print axioms ECPoints.Conductor.HaarFinite.HistoryExponent.recording_power
