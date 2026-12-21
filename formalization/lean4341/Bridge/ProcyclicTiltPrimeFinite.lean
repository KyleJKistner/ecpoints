import Bridge.ProcyclicTiltPrimeBound
import Bridge.ProcyclicTiltPrimeExact

/-!
# Specialization to good marked draws, even when no old pair exists
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)

local notation "R₂" => panel p d π E S hp hG hb (X := X)

open ECPoints.Drift ECPoints.PowerLocal.Conditioning
local notation "H₂" => (R₂) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "full₃" => π.comp x.val.val.val

variable (i : Fin K.m) (y : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
    (hy : y ∈ prefixCell p d π E S hp hG hb K x i)
local notation "U₃" => Tree.Ordered.schedule (H₂) y
local notation "q₃" => Schedule.place (U₃) i
local notation "k₃" => Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i
open ECPoints.Curve.Record (Cycle classes values BaseGal)
open ECPoints.Curve.Record.Kummer (pair)
open OAI.NumberTheory.RankCircuits.XL Reef

include x in
theorem slot_active : K.C i ∈ Margin.active π := by
  let a := draw p d π E S hp hG hb K x
  rw [← a.tags i]
  have h : a.schedule.place i ∈ Site.selected p d π E S hp hG x.val := by
    rw [← mem_coe,← a.sweep]
    exact ⟨i,rfl⟩
  exact ((Site.mem_selected p d π E S hp hG hb x.val _).mp h).2.2

omit [Fintype G] in
theorem probability_order :
    probability p d π (K.C i) = 1 / (p.val:ℚ) ^ (d+1-(k₃)) := by
  rw [probability,Pivot.card_map,Sampling.cyclic_card,Nat.cast_pow,Nat.cast_pow]
  have ht : (p.val:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  rw [div_eq_div_iff (pow_ne_zero _ ht) (pow_ne_zero _ ht),← pow_add,
    Nat.add_sub_of_le (Pivot.degree_spec p d π (K.C i)).1,one_mul]

variable {C : Subgroup G} {δ : ℝ}

/-- At the same number field and the same actual prefix, without needing
any independent old classes for the activity test. -/
theorem exact_actual (hi : (residual E p).IsIrreducible)
    (good : GoodSample E p S hp hG d π δ C X x.val) :
    ∃ n : ℕ, Nat.card (K.C i) = p.val ^ (n+1) ∧
      ∃ hk : (k₃) ≤ n+1, 0 < (k₃) ∧
        Exact E p d n (k₃) hk K.fixed (ξ₃) (m := 0) Fin.elim0 ∧
        ∀ w : (H₂).Witness i x, ∃ z : Fin 2 → Cycle E p, classes E p z = w.pair ∧
          Exact E p d n (k₃) hk K.fixed (ξ₃) z := by
  obtain ⟨q,hne,hq,ht,_,sur⟩ := pivot p d π E S hp hG hb K x good
  obtain ⟨cyc,non⟩ := (Margin.mem_active π).mp (slot_active p d π E S hp hG hb K x i)
  obtain ⟨n,hn⟩ := Pivot.cyclic_card p (K.C i) hG cyc
  have hk := Pivot.degree_le_height p d π (K.C i) hn
  have hk' := (Pivot.degree_spec p d π (K.C i)).1
  refine ⟨n,hn,hk,(Pivot.degree_pos_iff p d π (K.C i)).mpr non,?_,?_⟩
  · exact exact_of_silent E p d n (k₃) hk K.fixed (ξ₃) _ q hne hq ht (sur i)
      hp hi hk' linearIndependent_empty_type
  · intro w
    obtain ⟨z,hz,ind⟩ := cycles_of_witness p d π E S hp hG hb K x i w
    exact ⟨z,hz,exact_of_silent E p d n (k₃) hk K.fixed (ξ₃) z q hne hq ht (sur i)
      hp hi hk' ind⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.slot_active
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.probability_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.exact_actual
