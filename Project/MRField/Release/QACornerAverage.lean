import MRField.Release.QACornerBase
import MRField.Release.QACornerArch

/-!
# Archimedean tests at odd residue characteristic

The norm sum kills the cohomology of a finite group. Bézout removes
that factor on any bounded primary cochain.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace QACorner
open MRField
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    (ρ : DiscreteAction G M)

theorem average [Finite G] {x : G → M} (hx : ρ.crossed x) :
    Nat.card G • x ∈ ρ.boundaries := by
  let := Fintype.ofFinite G
  refine ⟨-(∑ a, x a),funext fun g => ?_⟩
  have e := Equiv.sum_comp (Equiv.mulLeft g) x
  change (∑ a : G, x (g*a)) = ∑ a, x a at e
  simp only [hx.2,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,← map_sum] at e
  rw [DiscreteAction.boundary,map_neg,Pi.smul_apply,Nat.card_eq_fintype_card]
  exact (by rw [neg_sub_neg]; exact sub_eq_iff_eq_add.mpr e.symm)

theorem coprime_cancel {N : Type} [AddCommGroup N] (H : AddSubgroup N)
    {a b : ℕ} (h : Nat.Coprime a b) {x : N} (ha : a • x ∈ H) (hb : b • x = 0) :
    x ∈ H := by
  have e := congrArg (fun c : ℤ => c • x) (Nat.gcd_eq_gcd_ab a b)
  change (Nat.gcd a b : ℤ) • x = _ at e
  simp only [h.gcd_eq_one,Nat.cast_one,one_smul,add_smul] at e
  rw [mul_comm (a : ℤ),mul_comm (b : ℤ),mul_smul,mul_smul,
    natCast_zsmul,natCast_zsmul,hb,smul_zero,add_zero] at e
  exact e.symm ▸ H.zsmul_mem ha _

namespace Kummer
open MRField.Orbit SAV
variable {k K B : Type} [Field k] [Field K] [Field B]
    [Algebra k K] [Algebra k B] (A : AbVar k)
    {p t : ℕ} [hp : Fact p.Prime] (φ : GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {z : GK K → Change.fibre A p t K}

theorem small_group (odd : 2 < p) (f : Lift k K B)
    (small : Finite (GK B) ∧ Nat.card (GK B) ≤ 2)
    (crossed : (Change.model A φ hc).crossed z)
    {n : ℕ} (kill : ∀ g, (Change.D A p t K ^ n) (z g) = 0) :
    z ∈ Change.test A φ hc f := by
  let := small.1
  have hp' : Nat.Coprime (Nat.card (GK B)) (p^n) :=
    (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt Nat.card_pos (small.2.trans_lt odd))).symm.pow_right _
  let β := Change.model A (φ.comp f.res) (Change.local_char _ _ hc)
  apply coprime_cancel β.boundaries hp' (average β (Change.pull_cycles A f φ hc crossed))
  rw [← map_nsmul]
  have k : p^n • z = 0 :=
    funext fun g => (ramified p t (pointAction A K) φ hc).killed (kill g)
  rw [k,map_zero]

end Kummer
end QACorner
#print axioms QACorner.average
#print axioms QACorner.coprime_cancel
#print axioms QACorner.Kummer.small_group
