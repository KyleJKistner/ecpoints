import Bridge.PowerStageProfile

/-!
# The rank change from the relaxed localization line

For an effective width-one step, the previous localization vanishes
exactly in the upward case. The converse implies a rank drop from
every nonzero previous localization. The only duality input here is
self-annihilation of the relaxed image at the current site.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 205000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open Selmer Primitive ContinuousFibre ArithDual.Audit ResidualRows
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
open Module ECPoints.PrimePowerSwitch
open scoped Classical
variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

local notation "W" => localSpace E p q d α
local notation "U" => Curve.unramifiedAt E p q
local notation "k" => ZMod p
local notation "A" => Higher.tupleSel E p d (decoded p d α)

open MarkedData
local notation "C" => Multiplicative (ZMod (p.val^(d+1)))
variable (lcα : IsLocallyConstant α) (odd : 3 ≤ p.val)
open Filter
variable (T : Set Nat.Primes)
local notation "r" => Curve.restrictAt E p q
local notation "X" => stage E p d α T
local notation "Y" => stage E p d α (insert q T)
local notation "F" => retainedEffective E p d α
local notation "H" => Curve.classesAt E p q
local notation "V" => Curve.residualH1 E p

def omitAt : Submodule (k) (V) :=
  ⨅ v, ⨅ _ : v ≠ q, (stageAt E p d α T v).comap (Curve.restrictAt E p v)

def openImage : Submodule (k) (H) := (omitAt E p q d α T).map (r)

local notation "D" => omitAt E p q d α T
local notation "I" => openImage E p q d α T

theorem mem_omitAt (x : (V)) :
    x ∈ (D) ↔ ∀ v, v ≠ q → Curve.restrictAt E p v x ∈ stageAt E p d α T v := by
  simp only [omitAt,Submodule.mem_iInf,Submodule.mem_comap]

theorem stage_new_iff (ht : q ∉ T) (x : (V)) :
    x ∈ (X) ↔ x ∈ (D) ∧ (r) x ∈ (W) := by
  rw [mem_stage,mem_omitAt]
  constructor
  · exact fun h => ⟨fun v _ => h v,by simpa only [stageAt,ite_eq_right ht] using h q⟩
  · rintro ⟨h,hq⟩ v
    by_cases hv : v = q
    · subst v
      rwa [stageAt,ite_eq_right ht]
    exact h v hv

theorem stage_old_iff (x : (V)) :
    x ∈ (Y) ↔ x ∈ (D) ∧ (r) x ∈ (U) := by
  rw [mem_stage,mem_omitAt]
  constructor
  · intro h
    exact ⟨fun v hv => by rw [← stage_off E p q d α T hv]; exact h v,
      by simpa only [stageAt,ite_eq_left (Set.mem_insert q T)] using h q⟩
  · rintro ⟨h,hq⟩ v
    by_cases hv : v = q
    · subst v
      rwa [stageAt,ite_eq_left (Set.mem_insert q T)]
    rw [stage_off E p q d α T hv]
    exact h v hv


theorem new_image (ht : q ∉ T) : (X).map (r) = (I) ⊓ (W) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,hq⟩ := (stage_new_iff E p q d α T ht x).mp hx
    exact ⟨⟨x,h,rfl⟩,hq⟩
  · rintro ⟨⟨x,h,rfl⟩,hq⟩
    exact ⟨x,(stage_new_iff E p q d α T ht x).mpr ⟨h,hq⟩,rfl⟩

theorem old_image : (Y).map (r) = (I) ⊓ (U) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,hq⟩ := (stage_old_iff E p q d α T x).mp hx
    exact ⟨⟨x,h,rfl⟩,hq⟩
  · rintro ⟨⟨x,h,rfl⟩,hq⟩
    exact ⟨x,(stage_old_iff E p q d α T x).mpr ⟨h,hq⟩,rfl⟩

def Jump : Prop :=
  ((∀ x ∈ (Y), (r) x = 0) ∧ finrank (k) (X) = finrank (k) (Y) + 1) ∨
  ((∃ x ∈ (Y), (r) x ≠ 0) ∧ finrank (k) (Y) = finrank (k) (X) + 1)

include odd lcα in
theorem jump_of_perp (ht : q ∉ T) (hq : q ∈ (F)) (hw : width E p q = 1)
    (perp : SelfPerp E p q (I)) : Jump E p q d α T := by
  have h := stage_balance E p q d α lcα odd T
  have dim := (intrinsic_width E p q d α odd lcα hq.1).trans hw
  have hq₀ : q ≠ p := fun e => hq.1.1 (.inl e)
  have hg : Ramification.Good E q := by_contra fun hn => hq.1.1 (.inr hn)
  have dimU : finrank (k) (U) = 1 :=
    (Curve.unramified_good_frob E p q hq₀ hg).trans hw
  have hc := effective_complement E p q d α lcα odd hq
  rw [old_image,new_image E p q d α T ht] at h
  rcases effective_axis E p q d α lcα odd hq hw _ perp with e|e
  · right
    rw [e,hc.symm.inf_eq_bot,inf_idem,dimU,finrank_bot,add_zero] at h
    refine ⟨?_,h⟩
    have he : (Y).map (r) ≠ ⊥ := by
      rw [old_image,e,inf_idem]
      exact fun hz => by rw [hz,finrank_bot] at dimU; contradiction
    obtain ⟨_,⟨x,hx,rfl⟩,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
    exact ⟨x,hx,hn⟩
  · left
    rw [e,hc.inf_eq_bot,inf_idem,dim,finrank_bot,add_zero] at h
    refine ⟨fun x hx => ?_,h.symm⟩
    have he : (Y).map (r) = ⊥ := by rw [old_image,e,hc.inf_eq_bot]
    exact (Submodule.eq_bot_iff _).mp he _ ⟨x,hx,rfl⟩

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.jump_of_perp
