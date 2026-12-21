import Bridge.PowerReplacementModeProduct
import Bridge.ProcyclicHarmonicStable

/-!
# Single-mode events on absolute Galois groups of number fields

The relative action factors through the same kernel as restriction to
the number field. The absolute event has one element per silent element
of the attained linear group, counted before any choice of prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

section Transport
variable {A Y Z : Type*} [Group A] [Group Y] [Group Z] (r : A →* Y) (f : A →* Z)
  (P : Z → Prop) (ker : r.ker = f.ker)

def transferred (y : Y) : Prop := ∃ a, r a = y ∧ P (f a)

include ker in
theorem match_iff (a b : A) : r a = r b ↔ f a = f b := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,ker,
    MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]

include ker in
theorem transfer_test (a : A) : transferred r f P (r a) ↔ P (f a) := by
  constructor
  · rintro ⟨b,hb,h⟩
    exact (match_iff r f ker b a).mp hb ▸ h
  · exact fun h => ⟨a,rfl,h⟩

include ker in
theorem transfer_count (sur : Function.Surjective f) :
    Nat.card {y // transferred r f P y} = Nat.card {z // P z} := by
  choose a ha using sur
  let u : {z // P z} → {y // transferred r f P y} := fun z =>
    ⟨r (a z.val),a z.val,rfl,by rw [ha]; exact z.property⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective u ?_)
  constructor
  · intro i j h
    have he := (match_iff r f ker (a i.val) (a j.val)).mp (congrArg Subtype.val h)
    exact Subtype.ext (by rw [ha,ha] at he; exact he)
  · rintro ⟨_,b,rfl,hb⟩
    exact ⟨⟨_,hb⟩,Subtype.ext ((match_iff r f ker _ _).mpr (ha _))⟩

end Transport

open ECPoints.Curve.Record
open Module IntermediateField
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n) (u : Nat.Primes → ℕ)
local notation "χ₀" => Mode.character p (k+1) B u n (Nat.succ_le_succ hk)
local notation "L₀" => Kummer.linearField E p n
local notation "M₀" => Mode.field p (k+1) B u (Kummer.linearField E p n)
local notation "Γ₀" => LinearImage E p n
local notation "Π₀" => (modePair E p k n B hk u)

variable [Normal ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]
local notation "r₀" => (AlgEquiv.restrictNormalHom (M₀) (K₁ := QB) (F := ℚ))
local notation "b₀" => MonoidHom.comp (r₀) (Subgroup.subtype (BaseGal p n))

def modeEvent : Gal((M₀)/ℚ) → Prop :=
  transferred (b₀) (Π₀) (fun z => Sampling.Quiet E p n z.1 ∧ z.2 = 1)

theorem restriction_kernel : (b₀).ker = (Π₀).ker := by
  rw [mode_ker E p k n B hk u,← IntermediateField.restrictNormalHom_ker]
  rfl

theorem event_count (sur : Function.Surjective (Π₀)) :
    Nat.card {y // modeEvent E p k n B hk u y} =
      Nat.card {v : Γ₀ // Sampling.Quiet E p n v} := by
  unfold modeEvent
  rw [transfer_count _ _ _ (restriction_kernel E p k n B hk u) sur]
  refine Nat.card_congr ⟨fun z => ⟨z.val.1,z.property.1⟩,
    fun v => ⟨(v.val,1),v.property,rfl⟩,?_,?_⟩
  · rintro ⟨⟨v,z⟩,h,hz⟩
    exact Subtype.ext (Prod.ext rfl hz.symm)
  · exact fun _ => rfl

theorem event_relative (g : BaseGal p n) :
    modeEvent E p k n B hk u ((r₀) g.val) ↔
      Sampling.width p (residual E p g.val) = 0 ∧
      g.val (Mode.radical p (k+1) B u) = Mode.radical p (k+1) B u := by
  have h := transfer_test (b₀) (Π₀) (fun z => Sampling.Quiet E p n z.1 ∧ z.2 = 1)
    (restriction_kernel E p k n B hk u) g
  refine h.trans ?_
  apply and_congr Iff.rfl
  rw [Subtype.ext_iff]
  exact character_fixed p k n B hk u g

theorem event_absolute (g : GQ) :
    modeEvent E p k n B hk u ((r₀) g) ↔
      Sampling.width p (residual E p g) = 0 ∧
      g ∈ (Mode.field p (k+1) B u (cut (level p n))).fixingSubgroup := by
  erw [fixing_root (cut (level p n)) (Mode.radical p (k+1) B u) g]
  by_cases h : g ∈ BaseGal p n
  · rw [and_iff_right h]
    exact event_relative E p k n B hk u ⟨g,h⟩
  · refine iff_of_false ?_ (fun e => h e.2.1)
    rintro ⟨a,he,_⟩
    have hm : a.val⁻¹ * g ∈ (M₀).fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker,MonoidHom.mem_ker,
        map_mul,map_inv,inv_mul_eq_one]
      exact he
    have hb : a.val⁻¹ * g ∈ BaseGal p n :=
      fixingSubgroup_antitone ((Kummer.linear_le E p n).trans (Mode.le_field _ _ _ _ _)) hm
    have e := (BaseGal p n).mul_mem a.property hb
    rw [mul_inv_cancel_left] at e
    exact h e

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.transfer_count
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.event_count
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.event_absolute
