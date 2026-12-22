import Bridge.ProcyclicTiltModeMass
import Bridge.PowerDecisions

/-!
# The width-one event is constant on generators of cyclic subgroups
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes
open Filter Finset
open scoped Topology Classical



open ECPoints.Curve.Record OAI.NumberTheory.RankCircuits XL North Reef
open ECPoints.Conductor ECPoints.Global.NorthBridge
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module IntermediateField NumberField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (d n k : ℕ) (T : Finset Nat.Primes) (u : Nat.Primes → ℕ)
    (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)

local notation "A₀" => level p n
local notation "B₀" => Kummer.linearField E p n
local notation "L₀" => exposure E p (level p n) z ξ
local notation "F₀" => Mode.field p k T u (exposure E p (level p n) z ξ)

variable (lc : IsLocallyConstant ξ) (hk : k ≤ n+1)

variable (e : ℕ) (test : Bool)

variable [Normal ℚ (Mode.field p k T u (exposure E p (level p n) z ξ))]
local notation "r₀" => (AlgEquiv.restrictNormalHom (F₀) (K₁ := QB) (F := ℚ))
local notation "P₀" => event E p d n k T u ξ z e test
local notation "O₀" => liftEvent (r₀) (P₀)

theorem width_power (g : GQ) (j : ℕ) :
    width p (residual E p g) ≤ width p (residual E p (g^j)) := by
  apply Submodule.finrank_mono
  intro x h
  rw [LinearMap.mem_ker,LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero] at h ⊢
  induction j with
  | zero => rw [pow_zero,map_one,Module.End.one_apply]
  | succ j ih => rw [pow_succ,map_mul,Module.End.mul_apply,h,ih]

theorem vanish_power (g : GQ) (j : ℕ) (h : Vanish E p z g) :
    Vanish E p z (g^j) := by
  intro i
  obtain ⟨w,hw⟩ := h i
  refine ⟨w,?_⟩
  induction j with
  | zero => rw [pow_zero,map_one,Module.End.one_apply,sub_self,values_one,Pi.zero_apply]
  | succ j ih =>
    rw [pow_succ,values_mul,← hw,map_sub,← ih,map_mul,Module.End.mul_apply]
    abel

omit [Normal ℚ (Mode.field p k T u (exposure E p (level p n) z ξ))] in
theorem event_power (hd : k ≤ d+1) (g : GQ) (j : ℕ) (h : (P₀) g)
    (w : width p (residual E p (g^j)) = 1) : (P₀) (g^j) := by
  refine ⟨?_,w,?_⟩
  · rw [root_fixed]
    exact Subgroup.pow_mem _ ((root_fixed p n k T u e g).mp h.1) j
  intro t
  obtain ⟨ha,hz⟩ := h.2.2 t
  refine ⟨?_,vanish_power E p z g j hz⟩
  rw [map_pow,Effective,← PowerLocal.power_value p d hd,pow_right_comm,
    (PowerLocal.power_value p d hd _).mpr ha,one_pow]

include lc in
theorem generators (hd : k ≤ d+1)
    [FiniteDimensional ℚ (Mode.field p k T u (exposure E p (level p n) z ξ))] :
    ∀ a b, Subgroup.zpowers a = Subgroup.zpowers b → ((O₀) a ↔ (O₀) b) := by
  intro a b h
  obtain ⟨x,rfl⟩ := AlgEquiv.restrictNormalHom_surjective QB a
  obtain ⟨y,rfl⟩ := AlgEquiv.restrictNormalHom_surjective QB b
  have mono (a b : GQ) (he : (r₀) b ∈ Subgroup.zpowers ((r₀) a)) :
      width p (residual E p a) ≤ width p (residual E p b) ∧
      ((P₀) a → width p (residual E p b) = 1 → (P₀) b) := by
    obtain ⟨j,hj : (r₀) a ^ j = (r₀) b⟩ := mem_powers_iff_mem_zpowers.mpr he
    rw [← map_pow] at hj
    have hr := (same E p d n k T u ξ z lc _ _ hj).2.2.1
    refine ⟨hr ▸ width_power E p a j,fun ok w => ?_⟩
    have ha := event_power E p d n k T u ξ z e test hd a j ok (hr.symm ▸ w)
    rwa [← absolute E p d n k T u ξ z lc,hj,absolute E p d n k T u ξ z lc] at ha
  have ab := mono x y (h.ge (Subgroup.mem_zpowers _))
  have ba := mono y x (h.le (Subgroup.mem_zpowers _))
  have eq := ab.1.antisymm ba.1
  rw [absolute E p d n k T u ξ z lc,absolute E p d n k T u ξ z lc]
  exact ⟨fun h => ab.2 h (eq.symm.trans h.2.1),fun k => ba.2 k (eq.trans k.2.1)⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.width_power
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.vanish_power
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.event_power
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.generators
