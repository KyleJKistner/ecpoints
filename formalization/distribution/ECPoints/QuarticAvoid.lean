import ECPoints.LocalEmbedding
import ECPoints.QuarticGalois

/-!
# Escape from every fixed number field

Use the pencil u=v and w=1. A prime dividing v to order one has no
degree-one embedding of the quartic into its local field. This gives
infinitely many examples with rank gain, without a uniformity theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace ECPoints.Lines
open Polynomial PadicInt

def pencil (a : ℤ) : Line := ⟨a,a,0⟩

def obstruction {R : Type} [CommRing R] (v z : R) : R :=
  (z^2-9*z+27*(1+v-v^2))^2 - 4*v*(z^3-81*v^2*z)

theorem pencil_eq (a : ℤ) :
    let l := pencil a
    obstruction (l.v:l.K) (9*l.v*l.x) = 0 := by
  let l := pencil a
  have h := l.quartic
  have hu : l.u = l.v := rfl
  have hw : l.w = 1 := by simp [l,pencil,Line.w]
  unfold Line.A Line.B Line.C₀ at h
  rw [hu,hw] at h
  push_cast at h
  change obstruction (l.v:l.K) (9*l.v*l.x) = 0
  unfold obstruction
  linear_combination 729*h

theorem integral {p : ℕ} [Fact p.Prime] (v : ℤ) (z : ℚ_[p])
    (h : obstruction (v:ℚ_[p]) z = 0) :
    ∃ w : ℤ_[p], obstruction (v:ℤ_[p]) w = 0 := by
  let V : ℤ_[p] := v
  let f : ℤ_[p][X] :=
    (X^2-9*X+C (27*(1+V-V^2)))^2 - C (4*V)*(X^3-C (81*V^2)*X)
  have hf : f.Monic := by unfold f; monicity!
  have hi : IsIntegral ℤ_[p] z := by
    refine ⟨f,hf,?_⟩
    change aeval z f = 0
    simp only [f,V,map_add,map_sub,map_pow,map_mul,aeval_X,aeval_C,map_intCast,map_one,map_ofNat]
    exact h
  obtain ⟨w,hw⟩ := (isIntegrallyClosed_iff ℚ_[p]).mp (inferInstance : IsIntegrallyClosed ℤ_[p]) hi
  refine ⟨w,?_⟩
  apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
  simp only [obstruction,map_sub,map_pow,map_add,map_mul,map_zero,map_one,map_intCast,map_ofNat,hw]
  exact h

theorem impossible {p : ℕ} [Fact p.Prime] {v t : ℤ} (hv : v = (p:ℤ)*t)
    (ht : (t:ZMod p) ≠ 0) (h4 : (4:ZMod p) ≠ 0) (h27 : (27:ZMod p) ≠ 0)
    (z : ℤ_[p]) (h : obstruction (v:ℤ_[p]) z = 0) : False := by
  let r := z^2-9*z+27*(1+v-v^2)
  have red : toZMod (v:ℤ_[p]) = 0 := by simp [hv]
  have eq : r^2 = 4*(v:ℤ_[p])*(z^3-81*v^2*z) := sub_eq_zero.mp h
  have hr : toZMod r = 0 := by
    have e := congrArg toZMod eq
    simpa [red,map_ofNat] using e
  have hz : toZMod z ≠ 0 := by
    intro e
    apply h27
    simpa [r,e,red,map_ofNat] using hr
  have dr : (p:ℤ_[p]) ∣ r := by
    rwa [← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod,RingHom.mem_ker]
  obtain ⟨s,hs⟩ := dr
  rw [hs,hv,Int.cast_mul,Int.cast_natCast] at eq
  have e : (p:ℤ_[p])*s^2 = 4*t*(z^3-81*((p:ℤ_[p])*t)^2*z) := by
    apply mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℤ_[p]) ≠ 0)
    linear_combination eq
  have hh := congrArg toZMod e
  simp [map_ofNat,h4,ht,hz] at hh


theorem exclude (p : ℕ) [Fact p.Prime] (h : (715*4*27:ZMod p) ≠ 0) :
    ∃ a : ℤ, IsEmpty ((pencil a).K →ₐ[ℚ] ℚ_[p]) := by
  rw [ne_eq,mul_eq_zero,mul_eq_zero,not_or,not_or] at h
  obtain ⟨a,t,e,ht⟩ := PrimeValue.denominator h.1.1
  refine ⟨a,⟨fun j => ?_⟩⟩
  let l := pencil a
  let z := 9*l.v*l.x
  have hz : obstruction (l.v:l.K) z = 0 := pencil_eq a
  have loc : obstruction (l.v:ℚ_[p]) (j z) = 0 := by
    simpa only [obstruction,map_sub,map_pow,map_add,map_mul,map_zero,map_one,
      map_intCast,map_ofNat] using congrArg j hz
  obtain ⟨r,hr⟩ := integral l.v _ loc
  exact impossible (v := l.v) e ht h.1.2 h.2 r hr

theorem escape (F : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] :
    ∃ a : ℤ, IsEmpty ((pencil a).K →ₐ[ℚ] F) := by
  obtain ⟨p,hp,hn,⟨j⟩⟩ := PrimeValue.padic F (715*4*27) (by decide)
  push_cast at hn
  obtain ⟨a,ha⟩ := exclude p (by norm_num; exact hn)
  exact ⟨a,⟨fun i => ha.false (j.comp i)⟩⟩

open WeierstrassCurve WeierstrassCurve.Affine Descent

/-- A full symmetric quartic with two new ranks outside any fixed finite extension. -/
theorem fresh (F : Type) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] :
    ∃ l : Line, IsEmpty (l.K →ₐ[ℚ] F) ∧ Module.finrank ℚ l.K = 4 ∧
      Module.rank ℤ E0⟮ℚ⟯ + 2 ≤ Module.rank ℤ E0⟮l.K⟯ ∧
      let p := l.poly ℚ
      letI : Fact (p.Splits (algebraMap ℚ p.SplittingField)) :=
        ⟨IsSplittingField.splits _ _⟩
      Function.Bijective (Gal.galActionHom p p.SplittingField) := by
  obtain ⟨a,ha⟩ := escape F
  exact ⟨pencil a,ha,Line.degree_four _,Line.rank_gain _,Line.full_symmetric _⟩

end ECPoints.Lines
#print axioms ECPoints.Lines.fresh
