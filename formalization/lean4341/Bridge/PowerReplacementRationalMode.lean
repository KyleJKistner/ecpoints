import Bridge.PowerReplacementModeClass
import Bridge.PowerReplacementRationalError

/-!
# Absolute silent-mode events are rational conjugacy tests

Here the label constraint is vanishing of the given single Fourier
mode. No individual nonzero value of a raw label is prescribed.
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

open ECPoints.Exclusion.PrimeIdeals ECPoints.Curve.Record
open Module IntermediateField

section Transport
variable {A Y Z : Type*} [Group A] [Group Y] [Group Z] (r : A →* Y) (f : A →* Z)
  (P : Z → Prop) (ker : r.ker = f.ker)

include ker in
theorem transferred_generators [Finite Y] (h : Generators P) :
    Generators (transferred r f P) := by
  suffices mono : ∀ x y, Subgroup.zpowers x = Subgroup.zpowers y →
      transferred r f P x → transferred r f P y from
    fun x y e => ⟨mono x y e,mono y x e.symm⟩
  rintro _ y he ⟨a,rfl,hp⟩
  obtain ⟨n,hn,_⟩ := powers_of_generators he
  obtain ⟨m,hm,_⟩ := powers_of_generators he.symm
  refine ⟨a ^ n,by rw [map_pow,hn],(h _ _ ?_).mp hp⟩
  have e : f ((a ^ n) ^ m) = f a :=
    (match_iff r f ker _ _).mp (by rw [map_pow,map_pow,hn,hm])
  rw [map_pow] at e
  apply le_antisymm
  · rw [Subgroup.zpowers_le]
    exact e ▸ (Subgroup.zpowers (f (a ^ n))).pow_mem (Subgroup.mem_zpowers _) m
  · rw [Subgroup.zpowers_le,map_pow]
    exact (Subgroup.zpowers (f a)).pow_mem (Subgroup.mem_zpowers _) n

theorem width_generators (p : Nat.Primes) (r : Representation (ZMod p) A (Leaf p)) (d : ℕ) :
    Generators (fun x => Sampling.width p (r x) = d) := by
  intro x y h
  have e : LinearMap.ker (r x - 1) = LinearMap.ker (r y - 1) := by
    ext v
    let S : Subgroup A := {
      carrier := {g | r g v = v}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change r (a*b) v = v
        change r b v = v at hb
        rw [map_mul,Module.End.mul_apply,hb]
        exact ha
      inv_mem' := by
        intro a ha
        change r a v = v at ha
        change r a⁻¹ v = v
        have e := congrArg (r a⁻¹) ha
        rw [←Module.End.mul_apply,←map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at e
        exact e.symm }
    simp only [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero]
    exact Generators.subgroup S x y h
  change Sampling.width p (r x) = d ↔ Sampling.width p (r y) = d
  unfold Sampling.width
  rw [e]

theorem identity_generators : Generators (fun x : A => x = 1) :=
  Generators.subgroup (⊥ : Subgroup A)

theorem silent_product {Q : Y → Prop} (h : Generators Q) (Z : Type*) [Group Z] :
    Generators (fun z : Y × Z => Q z.1 ∧ z.2 = 1) := by
  have left := h.pull (MonoidHom.fst Y Z)
  have right := (identity_generators (A := Z)).pull (MonoidHom.snd Y Z)
  exact left.and right

end Transport

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n) (u : Nat.Primes → ℕ)
local notation "M₀" => Mode.field p (k+1) B u (Kummer.linearField E p n)
local notation "Γ₀" => LinearImage E p n

theorem quiet_generators : Generators (Sampling.Quiet E p n) := by
  let r : Representation (ZMod p) (Γ₀) (Leaf p) := {
    toFun g := Matrix.toLin' g.val.val
    map_one' := by
      rw [Subgroup.coe_one,Matrix.SpecialLinearGroup.coe_one,Matrix.toLin'_one]
      rfl
    map_mul' g h := by
      rw [Subgroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,Matrix.toLin'_mul]
      rfl }
  exact width_generators p r 0

variable [Normal ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    [FiniteDimensional ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]

theorem event_generators : Generators (modeEvent E p k n B hk u) := by
  unfold modeEvent
  apply transferred_generators _ _ _ (restriction_kernel E p k n B hk u)
  exact silent_product (quiet_generators E p n)
    (Mode.character p (k+1) B u n (Nat.succ_le_succ hk)).range

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.transferred_generators
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.width_generators
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.identity_generators
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.quiet_generators
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.event_generators
