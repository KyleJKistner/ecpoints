import Selmer.Frobenius
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement

/-!
# Changing the degree-one generator in a finite recording

A nonzero residue modulo p can be lifted to an exponent that still
generates the whole finite Frobenius group. For a silent element,
passing to this power preserves the primitive and multiplies the
corrected value by the exponent.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ECPoints.Global.Prime.Excision.Weight
open Function Module Selmer Selmer.Frobenius

variable {Γ : Type*} [Group Γ] {g : Γ}

structure Power (g : Γ) where
  n : ℕ
  m : ℕ
  back : (g ^ n) ^ m = g


theorem exists_power (g : Γ) [Finite Γ] {p : ℕ} [NeZero p] (a : (ZMod p)ˣ) :
    ∃ u : Power g, (u.n : ZMod p) = a.val := by
  let : NeZero (Nat.card Γ) := ⟨Nat.card_pos.ne'⟩
  let h := dvd_mul_right p (Nat.card Γ)
  obtain ⟨b,rfl⟩ := ZMod.unitsMap_surjective h a
  have hc := Nat.Coprime.of_dvd_right
    ((orderOf_dvd_natCard g).trans (dvd_mul_left (Nat.card Γ) p))
    (ZMod.val_coe_unit_coprime b)
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime hc
  refine ⟨⟨b.val.val,m,hm⟩,?_⟩
  change (b.val.val : ZMod p) = ZMod.castHom h (ZMod p) b.val
  rw [← map_natCast (ZMod.castHom h (ZMod p)) b.val.val,ZMod.natCast_zmod_val]

namespace Power

variable (u : Power g)

def map {Δ : Type*} [Group Δ] (f : Γ →* Δ) : Power (f g) where
  n := u.n
  m := u.m
  back := by rw [← map_pow,← map_pow,u.back]

variable {R W ι : Type*} [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} (c : Cochain f Γ ι)

private theorem fixed_power {h : Γ} {x : W} (e : c.L h x = x) (n : ℕ) :
    c.L (h ^ n) x = x := by
  induction n with
  | zero => rw [pow_zero,map_one,Module.End.one_apply]
  | succ n ih => rw [pow_succ,map_mul,Module.End.mul_apply,e,ih]

theorem silent [Finite W] (hg : c.Silent g) : c.Silent (g ^ u.n) := by
  refine ⟨by rw [map_pow,hg.1,one_pow],?_⟩
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_zero (c.L (g ^ u.n) - 1 : Module.End R W)).mpr
  intro x hx
  have h : c.L (g ^ u.n) x = x := sub_eq_zero.mp hx
  have e := fixed_power c h u.m
  rw [u.back] at e
  exact hg.2.injective ((sub_eq_zero.mpr e).trans (by rw [map_zero,sub_zero]))

private theorem primitive_power {x : ι → W} (h : c.Primitive g x) (n : ℕ) :
    c.Primitive (g ^ n) x := by
  rw [c.primitive_iff] at h ⊢
  induction n with
  | zero =>
    have e := c.transport_mul 1 g x
    rw [one_mul,h] at e
    exact (pow_zero g).symm ▸ e.symm
  | succ n ih => rw [pow_succ,c.transport_mul,h,ih]

private theorem Z_power {x : ι → W} (h : c.Primitive g x) (d : c.χ g = 1) (n : ℕ) :
    c.Z (g ^ n) x = n • c.Z g x := by
  induction n with
  | zero =>
    have e := c.Z_mul h 1
    rw [mul_one,d,one_smul] at e
    rw [pow_zero,zero_smul]
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  | succ n ih => rw [pow_succ', c.Z_mul h,d,one_smul,ih,succ_nsmul,add_comm]

theorem value [Finite W] (hg : c.Silent g) :
    c.value (g ^ u.n) = (u.n : R) • c.value g := by
  have he := c.primitive_unique (u.silent c hg) (primitive_power c (c.primitive_spec hg) u.n)
  rw [Cochain.value,he,Z_power c (c.primitive_spec hg) hg.1,Nat.cast_smul_eq_nsmul]
  rfl

end Power
end ECPoints.Global.Prime.Excision.Weight
#print axioms ECPoints.Global.Prime.Excision.Weight.exists_power
#print axioms ECPoints.Global.Prime.Excision.Weight.Power.silent
#print axioms ECPoints.Global.Prime.Excision.Weight.Power.value
