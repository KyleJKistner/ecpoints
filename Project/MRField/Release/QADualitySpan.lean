import MRField.Release.QADualityBlend
import MRField.Release.QADualityFraction

/-!
# A common denominator for a pair of integral expansions

The second action has the same coefficients in reversed multiplication
order. We first clear a rational expression on one side and only later
identify the other side by the pairing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace QADuality
variable {p : ℕ} [Fact p.Prime] {B R : Type} [Ring B] [Ring R] [Algebra ℤ_[p] R]
    (r : B →+* R) (H : B → B → Prop)
local notation "Q" => Fraction.RatRing p R
local notation "ι" => Fraction.lift p R

def Expand (x : Q) : Prop :=
  ∃ (d : ℤ_[p]) (u v : R), d ≠ 0 ∧ Blend ℤ_[p] r H u v ∧ ι u = algebraMap ℤ_[p] Q d * x

namespace Expand
variable {r H} {x y : Fraction.RatRing p R}

theorem pure {u v : B} (h : H u v) : Expand (p := p) r H (ι (r u)) :=
  ⟨1,_,_,one_ne_zero,Blend.pure h,by rw [map_one,one_mul]⟩

theorem multiple {u v : B} {w : R} {n : ℕ} (hn : 0 < n)
    (h : H u v) (eq : r u = n • w) : Expand (p := p) r H (ι w) :=
  ⟨n,_,_,Nat.cast_ne_zero.mpr hn.ne',Blend.pure h,by rw [eq,map_nsmul,nsmul_eq_mul,map_natCast]⟩

theorem scalar (ho : H 1 1) (z : ℚ_[p]) : Expand r H (algebraMap ℚ_[p] Q z) := by
  obtain ⟨m,b,e⟩ := Fraction.denominator z
  have nonzero := (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℤ_[p])^m,_,_,pow_ne_zero _ (Nat.cast_ne_zero.mpr nonzero),
    (Blend.pure ho).smul b,?_⟩
  rw [map_one,Algebra.smul_def,mul_one,AlgHom.commutes,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] Q,e,map_mul,map_pow,map_natCast,map_pow,map_natCast]

theorem add (hx : Expand r H x) (hy : Expand r H y) : Expand r H (x+y) := by
  obtain ⟨d,u,v,hd,h,hu⟩ := hx
  obtain ⟨b,w,z,hb,t,hw⟩ := hy
  refine ⟨d*b,_,_,mul_ne_zero hd hb,(h.smul b).add (t.smul d),?_⟩
  rw [map_add,map_smul,map_smul,hu,hw,Algebra.smul_def,Algebra.smul_def,
      ← mul_assoc,← mul_assoc,← map_mul,← map_mul,mul_comm b d,mul_add]

theorem mul (comp : ∀ {u v r s}, H u v → H r s → H (u*r) (s*v))
    (hx : Expand r H x) (hy : Expand r H y) : Expand r H (x*y) := by
  obtain ⟨d,u,v,hd,h,hu⟩ := hx
  obtain ⟨b,w,z,hb,t,hw⟩ := hy
  refine ⟨d*b,_,_,mul_ne_zero hd hb,h.mul comp t,?_⟩
  rw [map_mul,hu,hw,map_mul,mul_assoc,← mul_assoc x,(Algebra.commutes b x).symm,
    mul_assoc,mul_assoc]

theorem of_mem (ho : H 1 1) (comp : ∀ {u v r s}, H u v → H r s → H (u*r) (s*v))
    {S : Set Q} (hs : ∀ u ∈ S, Expand r H u) (hx : x ∈ Algebra.adjoin ℚ_[p] S) :
    Expand r H x := by
  induction hx using Algebra.adjoin_induction with
  | mem u h => exact hs u h
  | algebraMap z => exact scalar ho z
  | add _ _ _ _ h k => exact h.add k
  | mul _ _ _ _ h k => exact mul comp h k

theorem power {f : R} (inj : Function.Injective ι) (hx : Expand r H (ι f)) :
    ∃ (m : ℕ) (v : R), Blend ℤ_[p] r H (p^m • f) v := by
  obtain ⟨d,u,v,hd,h,hu⟩ := hx
  have he := Fraction.remove_unit hd hu
  have e : ((PadicInt.unitCoeff hd)⁻¹).val • u = p^d.valuation • f := by
    apply inj
    rw [Algebra.smul_def,he,map_nsmul,nsmul_eq_mul,Nat.cast_pow]
  exact ⟨d.valuation,_,e ▸ h.smul ((PadicInt.unitCoeff hd)⁻¹).val⟩

end Expand
end QADuality
#print axioms QADuality.Expand.of_mem
#print axioms QADuality.Expand.power
