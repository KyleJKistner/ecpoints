import MRField.Release.ScoutLeft

/-!
# Fixed precision for both radicals

If d controls the ordinary Weil form, c = e v_p(d) works simultaneously
at every level in the cyclotomic parameter. On the other hand a level r
cocycle can be evaluated with p^m-th roots as soon as r ≤ e m.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5300
namespace MRScout.Loss
open MRField Orbit MRScout.Normal MRScout.Abelian
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open scoped Classical
variable {M G₀ : Type} [AddCommGroup M] [Group G₀] [TopologicalSpace G₀]
    {ρ : DiscreteAction G₀ M} {F : AddMonoid.End M} {p e r d : ℕ}

theorem exact_power (h : Ramified ρ F p e) (m : ℕ) (x : M) :
    (F ^ (e*m)) x = 0 ↔ p^m • x = 0 := by
  obtain ⟨u,_,hc,he⟩ := h.units
  have eq : (u^m).val * F^(e*m) = (↑(p^m) : AddMonoid.End M) := by
    rw [pow_mul,Units.val_pow_eq_pow_val,← (hc.symm.pow_right e).mul_pow,(hc.symm.pow_right e).eq,he,
      Nat.cast_pow]
  change _ ↔ (↑(p^m) : AddMonoid.End M) x = 0
  rw [← eq,MRField.end_mul]
  constructor
  · intro hx
    rw [hx,map_zero]
  · intro hx
    have he' := congrArg ((u^m)⁻¹).val hx
    rw [← MRField.end_mul,Units.inv_mul,AddMonoid.End.one_apply,map_zero] at he'
    exact he'

theorem valuation (h : Ramified ρ F p e) (hp : p.Prime) (hd : 0 < d)
    (x : M) (hx : (F^r) x = 0) (ht : d • x = 0) :
    (F ^ (e * d.factorization p)) x = 0 := by
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (h.killed hx))
  have hdv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht
  rw [hk] at hdv
  rw [exact_power h,← addOrderOf_dvd_iff_nsmul_eq_zero,hk]
  exact pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hd.ne').mp hdv)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]
  [Algebra K ℂ] [IsScalarTower k K ℂ] (A : SAV.AbVar k)
  {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
  (j : AlgebraicClosure K →ₐ[K] ℂ) {p a : ℕ} [hp : Fact p.Prime]
  (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ) (r : ℕ)
local notation "G" => SAV.GK K
local notation "U" => (AlgebraicClosure K)ˣ
local notation "P" => A.Point (AlgebraicClosure K)
local notation "V" => Points p a P
local notation "D" => delta p a P
local notation "B" => block p a P
local notation "N" => p^(r+1)
local notation "τ" => twist (LastStep p a) (pointAction A K) φ hc

def cost (p a d : ℕ) [Fact p.Prime] := Coeff.e p a * d.factorization p

theorem both (hd : 0 < d) (ctrl : Bounds.Control A T d)
    (x : V) (hx : (D ^ r) x = 0)
    (h : (∀ y : V, (D ^ r) y = 0 → Correct.value A T j φ hc r x y = 0) ∨
        (∀ y : V, (D ^ r) y = 0 → Correct.value A T j φ hc r y x = 0)) :
    (D ^ cost p a d) x = 0 := by
  apply valuation (Orbit.ramified p a (pointAction A K) φ hc) hp.out hd x hx
  exact h.elim (Left.radical A T j φ hc r ctrl x hx) (Right.radical A T j φ hc r ctrl x hx)

theorem separate (hd : 0 < d) (ctrl : Bounds.Control A T d) (hp' : ¬ p ∣ d)
    (x : V) (hx : (D ^ r) x = 0)
    (h : (∀ y : V, (D ^ r) y = 0 → Correct.value A T j φ hc r x y = 0) ∨
        (∀ y : V, (D ^ r) y = 0 → Correct.value A T j φ hc r y x = 0)) :
    x = 0 := by
  have z := both A T j φ hc r hd ctrl x hx h
  rwa [cost,Nat.factorization_eq_zero_of_not_dvd hp',mul_zero,pow_zero,AddMonoid.End.one_apply] at z

theorem roots {m : ℕ} (hm : r ≤ Coeff.e p a * m) {x y : G → V}
    (xa : ∃ t, (τ).boundary t = x) (yb : ∃ t, (τ).boundary t = y)
    (hx : ∀ g, (D ^ r) (x g) = 0) (hy : ∀ g, (D ^ r) (y g) = 0) :
    ∃ c : G → U, IsLocallyConstant c ∧ (∀ g, c g ^ (p^m) = 1) ∧
      ∀ g u, c g * spin g (c u) / c (g*u) =
        (Correct.value A T j φ hc r (x g) ((τ).act g (y u))).toMul := by
  apply Correct.at_exponent A T j φ hc r xa yb hx hy (pow_pos hp.out.pos m)
  intro g
  exact (exact_power (Orbit.ramified p a (pointAction A K) φ hc) m (x g)).mp
    (level.mono D hm (show x g ∈ level D r from hx g))

end MRScout.Loss
#print axioms MRScout.Loss.both
#print axioms MRScout.Loss.separate
#print axioms MRScout.Loss.roots
