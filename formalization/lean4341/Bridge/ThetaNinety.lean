import Bridge.TwoKummer

/-!
# Descending a multiplicative coboundary to the Tate line

If a Tate-line two-cochain is a continuous coboundary in the units
of the algebraic closure, it is one in the line. Use the existing
Hilbert 90 calculation and divide out a principal cocycle.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Local.FieldBase
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Base
open Function Filter

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (b : FieldBase p ℓ G)

theorem descend_unit (c : G → (Qpbar ℓ)ˣ) (lc : IsLocallyConstant c)
    (a : G → G → ZMod p)
    (hc : ∀ g h, c g * b.act g (c h) / c (g*h) = root ℓ p (a g h)) :
    ∃ z : G → ZMod p, IsLocallyConstant z ∧ ∀ g h, b.T g (z h) - z (g*h) + z g = a g h := by
  have power (g h : G) :
      c (g*h) ^ p = b.act g (c h ^ p) * c g ^ p := by
    have e := root_pow ℓ p (a g h)
    rw [← hc,div_pow,mul_pow,div_eq_one] at e
    rw [map_pow,mul_comm]
    exact e.symm
  obtain ⟨u,hu⟩ := b.toBase.h90 (lc.comp (fun x => x ^ p)) power
  obtain ⟨v,hv⟩ := surj_pow (p := p) (ℓ := ℓ) u
  change v ^ p = u at hv
  subst u
  let d (g : G) := c g / (b.act g v / v)
  have hd (g : G) : d g ^ p = 1 := by
    change (c g / _) ^ p = _
    have h : c g ^ p = _ := hu g
    rw [div_pow,div_pow,← map_pow,h,div_self']
  choose z hz using fun g => exists_root ℓ p (hd g)
  have ld : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [lc.eventually_eq g,(b.toBase.lc_act v).eventually_eq g] with h e f
    exact congrArg₂ (· / ·) e (congrArg (· / v) f)
  refine ⟨z,?_,?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [ld.eventually_eq g] with h e
    exact inj_root ℓ p ((hz h).trans (e.trans (hz g).symm))
  · intro g h
    apply inj_root ℓ p
    rw [AddChar.map_add_eq_mul,AddChar.map_sub_eq_div,← b.act_root,hz,hz,hz,← hc]
    simp only [d,map_div,map_mul,MulAut.mul_apply]
    apply Additive.ofMul.injective
    have md (x y : (Qpbar ℓ)ˣ) :
        Additive.ofMul (x / y) = Additive.ofMul x - Additive.ofMul y := rfl
    have mm (x y : (Qpbar ℓ)ˣ) :
        Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y := rfl
    simp only [md,mm]
    abel

end ECPoints.Local.FieldBase

#print axioms ECPoints.Local.FieldBase.descend_unit
