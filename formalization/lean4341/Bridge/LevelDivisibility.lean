import Bridge.SelmerHermite

/-!
# Divisibility of finite-level Selmer counts

The point quotient and the torsion kernel are each submultiplicative
for divisibility. Combining this with the Kummer sequence propagates
finiteness from level p to all p-powers without Mordell–Weil or
finiteness of the full Tate–Shafarevich group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4200
namespace ECPoints.FG
variable (G : Type*) [AddCommGroup G] (m n : ℕ)

theorem quotient_mul : Nat.card (Q G (m*n)) ∣ Nat.card (Q G m) * Nat.card (Q G n) := by
  change (mult G (m*n)).range.index ∣ (mult G m).range.index * (mult G n).range.index
  have e : (mult G (m*n)).range = (mult G m).range.map (mult G n) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨mult G m y,⟨y,rfl⟩,(mul_smul n m y).symm.trans (by rw [mul_comm]; rfl)⟩
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨y,(show (m*n) • y = n • m • y by rw [mul_comm,mul_smul])⟩
  rw [e,AddSubgroup.index_map]
  exact mul_dvd_mul (AddSubgroup.index_dvd_of_le le_sup_left) dvd_rfl

theorem torsion_mul : Nat.card (mult G (m*n)).ker ∣
    Nat.card (mult G m).ker * Nat.card (mult G n).ker := by
  let f := (mult G m).comp (mult G (m*n)).ker.subtype
  have inc : f.range ≤ (mult G n).ker := by
    rintro _ ⟨y,rfl⟩
    change n • m • (y : G) = 0
    rw [← mul_smul,mul_comm]
    exact y.property
  have h (x : (mult G m).ker) : (x : G) ∈ (mult G (m*n)).ker := by
    change (m*n) • (x : G) = 0
    rw [mul_comm,mul_smul,show m • (x : G) = 0 from x.property,smul_zero]
  let e : f.ker ≃ (mult G m).ker :=
    ⟨fun x => ⟨x.val.val,x.property⟩,fun x => ⟨⟨x,h x⟩,x.property⟩,fun _ => rfl,fun _ => rfl⟩
  trans Nat.card f.ker * Nat.card f.range
  · rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]
    exact (f.ker.card_mul_index).symm.dvd
  · rw [Nat.card_congr e]
    exact mul_dvd_mul dvd_rfl (AddSubgroup.card_dvd_of_le inc)

end ECPoints.FG

namespace ECPoints.Count
open SAV
variable {k : Type} [Field k] [CharZero k] (A : AbVar k)
  (K : Type) [Field K] [Algebra k K] [NumberField K]

theorem sel_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.card (A.Sel K (m*n)) ∣ Nat.card (A.Sel K m) * Nat.card (A.Sel K n) := by
  rw [kummer_card A K (Nat.mul_pos hm hn), kummer_card A K hm, kummer_card A K hn,
    mul_mul_mul_comm]
  exact mul_dvd_mul (FG.quotient_mul ..) (FG.torsion_mul ..)

theorem sel_power (p : ℕ) (hp : 0 < p) (n : ℕ) :
    Nat.card (A.Sel K (p^n)) ∣ Nat.card (A.Sel K p)^n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have hz : ∀ x : A.Sel K 1, x = 0 := fun x => by simpa using A.smul_sel K 1 x
    have : Subsingleton (A.Sel K 1) := ⟨fun x y => (hz x).trans (hz y).symm⟩
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (sel_mul A K (pow_pos hp n) hp).trans (mul_dvd_mul ih dvd_rfl)

end ECPoints.Count

namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North
open Module
open scoped ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

theorem sel_level_dvd (hp : 3 ≤ p.val) (n : ℕ) :
    Nat.card ((variety E).Sel ℚ (p.val^n)) ∣
      p.val ^ (finrank (ZMod p) (residualSel E p) * n) := by
  have := residualSel_finite E p
  have h := Count.sel_power (variety E) ℚ p.val p.property.pos n
  rw [← Nat.card_congr (archiveSelmer E p hp).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := residualSel E p), ← pow_mul] at h
  simpa using h

theorem sel_level_finite (hp : 3 ≤ p.val) (n : ℕ) :
    Finite ((variety E).Sel ℚ (p.val^n)) :=
  Nat.finite_of_card_ne_zero
    (Nat.pos_of_dvd_of_pos (sel_level_dvd E p hp n) (pow_pos p.property.pos _)).ne'

theorem selInf_torsion_finite (hp : 3 ≤ p.val) (n : ℕ) :
    Finite (Profile.T ((variety E).SelInf ℚ p.val) p.val n) := by
  have := sel_level_finite E p hp n
  rw [← Bridge.level_range (variety E) ℚ p.val n]
  exact Finite.of_surjective _ ((variety E).ofLevel ℚ p.val n).rangeRestrict_surjective

end ECPoints.Curve

#print axioms ECPoints.Count.sel_power
#print axioms ECPoints.Curve.sel_level_dvd
#print axioms ECPoints.Curve.selInf_torsion_finite
