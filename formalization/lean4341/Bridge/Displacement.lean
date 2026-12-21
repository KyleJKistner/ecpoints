import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The point-stability obstruction

An inclusion with equal rank has torsion quotient. If all torsion is old,
the displacement of each point is an additive character of the acting
group into the old points. It factors through the quotient by old points.
This argument works for a noncommutative acting group as well.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ECPoints.Displacement
open Module

variable {M N G : Type} [AddCommGroup M] [AddCommGroup N] [Group G]
  (f : M →+ N) (s : G →* AddMonoid.End N)

theorem multiple [Module.Finite ℤ N] (hf : Function.Injective f)
    (hr : finrank ℤ M = finrank ℤ N) (y : N) :
    ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ f.range := by
  let S := f.toIntLinearMap.range
  have hs : finrank ℤ (N ⧸ S) = 0 := by
    have h := S.finrank_quotient_add_finrank
    have t : finrank ℤ S = finrank ℤ M := LinearMap.finrank_range_of_inj
      (f := f.toIntLinearMap) hf
    rw [t, hr] at h
    exact Nat.add_right_cancel (h.trans (Nat.zero_add _).symm)
  obtain ⟨n,hn⟩ := Module.finrank_eq_zero_iff_isTorsion.mp hs (x := S.mkQ y)
  refine ⟨n.val,nonZeroDivisors.ne_zero n.property,?_⟩
  exact (Submodule.Quotient.mk_eq_zero S).mp
    ((Submodule.Quotient.mk_smul S n.val y).trans hn)

def Old (f : M →+ N) : Prop := ∀ y, IsOfFinAddOrder y → y ∈ f.range
def Fixes (f : M →+ N) (s : G →* AddMonoid.End N) : Prop :=
  ∀ g x, s g (f x) = f x

variable (hf : Function.Injective f) (hr : finrank ℤ M = finrank ℤ N)
  (hold : Old f) (hfix : Fixes f s)

section
variable [Module.Finite ℤ N]
include hf hr hold hfix

theorem in_range (y : N) (g : G) : ∃ x, f x = s g y - y := by
  obtain ⟨n,hn,x,hx⟩ := multiple f hf hr y
  apply hold
  refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨n,hn,?_⟩
  rw [smul_sub, ← map_zsmul, ← hx, hfix g x, sub_self]

def delta (y : N) : Additive G →+ M :=
  AddMonoidHom.mk' (fun g => (in_range f s hf hr hold hfix y g.toMul).choose) (by
    intro a b
    apply hf
    rw [map_add f, (in_range f s hf hr hold hfix y _).choose_spec,
      (in_range f s hf hr hold hfix y _).choose_spec,
      (in_range f s hf hr hold hfix y _).choose_spec]
    have h : s a.toMul (s b.toMul y - y) = s b.toMul y - y := by
      obtain ⟨x,hx⟩ := in_range f s hf hr hold hfix y b.toMul
      rw [← hx,hfix]
    rw [map_sub] at h
    change s (a.toMul * b.toMul) y - y = _
    rw [map_mul]
    change s a.toMul (s b.toMul y) - y = _
    rw [← h]
    abel)

theorem delta_spec (y : N) (g : G) :
    f (delta f s hf hr hold hfix y (.ofMul g)) = s g y - y :=
  (in_range f s hf hr hold hfix y g).choose_spec

def characters : N →+ (Additive G →+ M) :=
  AddMonoidHom.mk' (delta f s hf hr hold hfix) (by
    intro a b
    refine AddMonoidHom.ext fun g => ?_
    obtain ⟨g,rfl⟩ := Additive.ofMul.surjective g
    apply hf
    rw [AddMonoidHom.add_apply, map_add f, delta_spec, delta_spec, delta_spec, map_add]
    abel)

theorem characters_apply (y : N) (g : G) :
    f (characters f s hf hr hold hfix y (.ofMul g)) = s g y - y :=
  delta_spec f s hf hr hold hfix y g

variable (descent : ∀ y, (∀ g, s g y = y) → y ∈ f.range)

include descent in
theorem exact : (characters f s hf hr hold hfix).ker = f.range := by
  ext y
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    apply descent
    intro g
    apply sub_eq_zero.mp
    rw [← characters_apply f s hf hr hold hfix, h]
    exact map_zero _
  · rintro ⟨x,rfl⟩
    refine AddMonoidHom.ext fun g => ?_
    obtain ⟨g,rfl⟩ := Additive.ofMul.surjective g
    apply hf
    rw [characters_apply, hfix, sub_self]
    exact (map_zero _).symm

def obstruction : (N ⧸ f.range) →+ (Additive G →+ M) :=
  QuotientAddGroup.lift f.range (characters f s hf hr hold hfix) (by
    rintro _ ⟨x,rfl⟩
    rw [AddMonoidHom.mem_ker]
    refine AddMonoidHom.ext fun g => ?_
    obtain ⟨g,rfl⟩ := Additive.ofMul.surjective g
    apply hf
    rw [characters_apply, hfix, sub_self]
    exact (map_zero _).symm)

include descent in
theorem obstruction_injective : Function.Injective (obstruction f s hf hr hold hfix) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective f.range y
  intro hx
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  rw [← exact f s hf hr hold hfix descent]
  exact hx

include descent in
theorem onto (H : ∀ d : Additive G →+ M, d = 0) : Function.Surjective f := by
  intro y
  change y ∈ f.range
  rw [← exact f s hf hr hold hfix descent]
  exact H _

end

theorem no_characters {p : ℕ} (hG : IsPGroup p G)
    (hM : ∀ x : M, p • x = 0 → x = 0) (d : Additive G →+ M) : d = 0 := by
  refine AddMonoidHom.ext fun g => ?_
  obtain ⟨g,rfl⟩ := Additive.ofMul.surjective g
  obtain ⟨n,hn⟩ := hG g
  have h : p^n • d (.ofMul g) = 0 := by
    rw [← map_nsmul, ← ofMul_pow,hn,ofMul_one,map_zero]
  clear hn
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_smul] at h
    exact ih (hM _ h)

end ECPoints.Displacement

#print axioms ECPoints.Displacement.obstruction_injective
#print axioms ECPoints.Displacement.onto
#print axioms ECPoints.Displacement.no_characters
