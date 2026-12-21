import Bridge.KummerSpecial

/-!
# Reduction identifies every local quotient prime to q

On a good integral model the reduction map on rational points induces
an isomorphism modulo every n coprime to q. We need no assertion of
surjectivity of the full reduction map. The special-fibre calculation
gives a finite presentation of the actual residual Kummer space.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200
namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive Bar ContinuousFibre ResidualRows KummerPreimage
open WeierstrassCurve Function Filter Module
open ECPoints.Local
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

open OAI.NumberTheory.Transcendence.Modularity

/-- A finite abelian group modulo a multiplier prime to q is represented
by points of order prime to q. -/
theorem primeTo_representative {A : Type} [AddCommGroup A] [Finite A]
    {n : ℕ} (hn : ¬q.val ∣ n) (x : A) :
    ∃ (y : A) (m : ℕ), ¬q.val ∣ m ∧ m • (x - n • y) = 0 := by
  let u := q.val ^ (Nat.card A).factorization q.val
  let m := Nat.card A / u
  have hm : ¬q.val ∣ m := Nat.not_dvd_ordCompl q.property Nat.card_pos.ne'
  have hu : m * u = Nat.card A :=
    (mul_comm m u).trans (Nat.ordProj_mul_ordCompl_eq_self _ _)
  have hnu : n.Coprime u :=
    ((q.property.coprime_iff_not_dvd.mpr hn).symm).pow_right _
  obtain ⟨a,b,hab⟩ := hnu.isCoprime
  have h : a • n • x + b • u • x = x := by
    simpa [add_smul,mul_smul] using (congrArg (· • x) hab)
  refine ⟨a • x,m,hm,?_⟩
  have hy : x - n • (a • x) = b • u • x := by
    rw [smul_comm n a,sub_eq_iff_eq_add',h]
  rw [hy,smul_comm m b, ← mul_smul,hu,
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x),smul_zero]

namespace ReductionData
variable {E q} {W : WeierstrassCurve ℤ_[q]} (R : ReductionData E W)

/-- The actual reduction-induced map on quotients. -/
def modMap (n : ℕ) :
    modPoints (localPoints E q) n →+ modPoints (Pt (shoal W)) n :=
  QuotientAddGroup.map _ _ R.toSpecial (by
    rintro _ ⟨x,rfl⟩
    exact ⟨R.toSpecial x,(map_nsmul R.toSpecial _ _).symm⟩)

variable [(shoal W).IsElliptic]

/-- Divisibility by n on local points is detected by reduction. -/
theorem divisible_iff {n : ℕ} (hn : ¬q.val ∣ n) (x : localPoints E q) :
    (∃ y, n • y = x) ↔ ∃ z, n • z = R.toSpecial x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨R.toSpecial y,(map_nsmul _ _ _).symm⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,hy,_⟩ := R.special_division hn x z hz
    exact ⟨y,hy.1⟩

/-- Reduction is bijective after quotienting both groups by n. -/
theorem modMap_bijective {n : ℕ} (hn : ¬q.val ∣ n) :
    Bijective (R.modMap n) := by
  let U := (nsmulAddMonoidHom (α := localPoints E q) n).range
  let V := (nsmulAddMonoidHom (α := Pt (shoal W)) n).range
  let π := QuotientAddGroup.mk' U
  let ρ := QuotientAddGroup.mk' V
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective U u
    have hx : R.toSpecial x ∈ V := (QuotientAddGroup.eq_zero_iff _).mp hu
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((R.divisible_iff hn x).mpr hx)
  · intro w
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective V w
    obtain ⟨y,m,hm,hy⟩ := primeTo_representative q hn x
    obtain ⟨z,hz,_⟩ := R.special_lift hm _ hy
    refine ⟨π z,?_⟩
    change ρ (R.toSpecial z) = ρ x
    have h : ρ (n • y) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨y,rfl⟩
    rw [hz.2,map_sub,h,sub_zero]

def modEquiv {n : ℕ} (hn : ¬q.val ∣ n) :
    modPoints (localPoints E q) n ≃+ modPoints (Pt (shoal W)) n :=
  AddEquiv.ofBijective (R.modMap n) (R.modMap_bijective hn)

theorem modEquiv_mk {n : ℕ} (hn : ¬q.val ∣ n) (x : localPoints E q) :
    R.modEquiv hn (QuotientAddGroup.mk x) = QuotientAddGroup.mk (R.toSpecial x) := rfl
end ReductionData


variable {q} {W : WeierstrassCurve ℤ_[q]}

theorem other_not_dvd (hne : q ≠ p) : ¬ q.val ∣ p.val := by
  simpa using residue_characteristic p hne 1

variable (h : Hosts E W) [(shoal W).IsElliptic] (hne : q ≠ p)

/-- The geometric Kummer image computed by the quotient on the special fibre. -/
def kummerReductionEquiv (h : Hosts E W) (hne : q ≠ p) :
    kummerSpace E p q ≃+ modPoints (Pt (shoal W)) p.val :=
  (pointsEquiv E p q).symm.trans ((reductionData E h).modEquiv (other_not_dvd p hne))

theorem kummerReduction_mk (x : localPoints E q) :
    kummerReductionEquiv E p h hne (pointsEquiv E p q (QuotientAddGroup.mk x)) =
      QuotientAddGroup.mk ((reductionData E h).toSpecial x) := by
  unfold kummerReductionEquiv
  rw [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  rfl

include h hne in
theorem kummer_special_order :
    p.val ^ finrank k (kummerSpace E p q) = Nat.card (Pull p.val (0 : Pt (shoal W))) := by
  rw [← quotient_order]
  exact (Nat.card_congr ((reductionData E h).modEquiv (other_not_dvd p hne)).toEquiv).trans
    (Points.card_cokernel (nsmulAddMonoidHom (α := Pt (shoal W)) p.val))

include h hne in
theorem kummer_special_positive :
    0 < finrank k (kummerSpace E p q) ↔ p.val ∣ Nat.card (Pt (shoal W)) := by
  let A := Pt (shoal W)
  let H := (nsmulAddMonoidHom (α := A) p.val).ker
  have e : p.val ^ finrank k (kummerSpace E p q) = Nat.card H :=
    kummer_special_order E p h hne
  constructor
  · intro hp
    exact dvd_trans (e ▸ (dvd_pow_self p.val hp.ne' : p.val ∣ p.val ^ finrank k
      (kummerSpace E p q)) : p.val ∣ Nat.card H) H.card_addSubgroup_dvd_card
  · intro hp
    obtain ⟨z,hz⟩ := exists_prime_addOrderOf_dvd_card' p.val hp
    apply Nat.pos_of_ne_zero
    intro hr
    rw [hr,pow_zero] at e
    have hmem : z ∈ H := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq hz)
    rw [AddSubgroup.card_eq_one.mp e.symm] at hmem
    have hzero : z = 0 := hmem
    rw [hzero,addOrderOf_zero] at hz
    exact p.property.ne_one hz.symm

include h hne in
theorem kummer_special_zero :
    kummerSpace E p q = ⊥ ↔ ¬p.val ∣ Nat.card (Pt (shoal W)) := by
  let := finite_at E p q
  rw [← kummer_special_positive E p h hne,not_lt,nonpos_iff_eq_zero,
      Submodule.finrank_eq_zero]

#print axioms primeTo_representative
#print axioms ReductionData.divisible_iff
#print axioms ReductionData.modMap_bijective
#print axioms ReductionData.modEquiv
#print axioms ReductionData.modEquiv_mk
#print axioms kummerReductionEquiv
#print axioms kummerReduction_mk
#print axioms kummer_special_order
#print axioms kummer_special_positive
#print axioms kummer_special_zero
end ECPoints.Curve
