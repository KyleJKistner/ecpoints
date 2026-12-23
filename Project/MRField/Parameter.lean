import MRField.Primitive

/-!
# The parameter on geometric points and invariant points
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]

structure Ramified (ρ : DiscreteAction G M) (D : AddMonoid.End M) (p e : ℕ) : Prop where
  positive : 0 < e
  stable : ρ.stable D
  units : ∃ u : (AddMonoid.End M)ˣ, ρ.stable u.val ∧ Commute D u.val ∧ D ^ e * u.val = p

namespace Ramified
open DiscreteAction
variable {ρ : DiscreteAction G M} {D : AddMonoid.End M} {p e : ℕ} (h : Ramified ρ D p e)
include h

theorem split : ∃ B : AddMonoid.End M, B * D = p ∧ D * B = p := by
  obtain ⟨u,_,hc,he⟩ := h.units
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.positive.ne'
  refine ⟨D ^ r * u.val,?_,?_⟩
  · rw [mul_assoc,hc.symm.eq,← mul_assoc,← pow_succ,he]
  · rw [← mul_assoc,← pow_succ',he]

theorem surj (hp : Function.Surjective (fun x : M => p • x)) :
    Function.Surjective D := by
  intro x
  obtain ⟨B,_,he⟩ := h.split
  obtain ⟨z,rfl⟩ := hp x
  exact ⟨B z,DFunLike.congr_fun he z⟩

theorem killed {x : M} {n : ℕ} (hz : (D^n) x = 0) : (p ^ n) • x = 0 := by
  obtain ⟨B,hb,hb'⟩ := h.split
  have hc : Commute B D := hb.trans hb'.symm
  change ((↑(p^n) : AddMonoid.End M) x) = 0
  rw [Nat.cast_pow,← hb,hc.mul_pow,end_mul,hz,map_zero]

theorem preserves {x : M} (hx : InfiniteOrder x) (hp : 0 < p) (n : ℕ) :
    InfiniteOrder ((D ^ n) x) := by
  intro q hq hq'
  have hh : (D ^ n) (q • x) = 0 := by rw [map_nsmul,hq']
  exact hx _ (Nat.mul_pos (pow_pos hp n) hq) (by rw [mul_smul]; exact h.killed hh)

theorem in_fixed (y : ρ.fixed) :
    ∃ z : ρ.fixed, (restrict h.stable ^ e) y = p • z := by
  obtain ⟨u,hu,_,he⟩ := h.units
  have hv : ρ.stable (u⁻¹).val := fun g => (hu g).units_inv_right
  refine ⟨restrict hv y,Subtype.ext ?_⟩
  have ee : D ^ e = p * (u⁻¹).val := by rw [← he,mul_assoc,Units.mul_inv, mul_one]
  have hv' (i : ℕ) : ((restrict h.stable ^ i) y).val = (D ^ i) y.val := by
    induction i with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ i hi =>
      rw [pow_succ',pow_succ',end_mul,end_mul]
      exact congrArg D hi
  rw [hv',ee]
  rfl

theorem primitive [Module.Finite ℤ ρ.fixed] (hp : p.Prime)
    (x : ρ.fixed) (hx : InfiniteOrder x) : ∃ y, Primitive (restrict h.stable) y :=
  exists_primitive hp _ h.in_fixed x hx

end Ramified

namespace Orbit
variable (p a : ℕ) [Fact p.Prime]
theorem ramified (ρ : DiscreteAction G M) (φ : G →* Indices p a) (hc : IsLocallyConstant φ) :
    Ramified (twist (LastStep p a) ρ φ hc) (delta p a M) p (Coeff.e p a) := by
  let f := Coeff.realizes (root p a M) (polynomial p a M)
  have hs : (twist (LastStep p a) ρ φ hc).stable (root p a M) :=
    shift_stable _ _ _ _ _
  have hf : ∀ y, (twist (LastStep p a) ρ φ hc).stable (f y) :=
    fun y g => Coeff.commutes _ _ (hs g) y
  have ed : f (Coeff.pi p a) = delta p a M := Coeff.realizes_pi _ _
  obtain ⟨u,hu⟩ := Coeff.ramified p a
  refine ⟨Coeff.e_pos _ _,ed ▸ hf _,Units.map f.toRingHom.toMonoidHom u,hf u.val,?_,?_⟩
  · rw [← ed]
    exact (Commute.all _ u.val).map f
  · change _ * f u.val = _
    rw [← ed,← map_pow,← map_mul,hu,map_natCast]

end Orbit
end MRField
#print axioms MRField.Ramified.primitive
#print axioms MRField.Orbit.ramified
