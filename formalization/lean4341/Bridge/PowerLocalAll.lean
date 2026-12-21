import Bridge.PowerLocalMarked
import Bridge.UnramifiedRecord

/-!
# All active places of a marked extension

The image in this file lives in Curve.classesAt and is compared directly
with Curve.unramifiedAt. The two implications are equivalences because
the unramified space has positive dimension at an active prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 200000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal
open ECPoints.Global.NorthBridge
open ECPoints.Local.Unramified (archive_positive archive_unramified)
open Selmer Primitive ContinuousFibre ArithDual.Audit
open scoped Matrix Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)

theorem move_criterion {L R : GLoc q →* Module.End (ZMod p) (Fin 2 → ZMod p)}
    (h : L = R) (Y : Positive R (𝓝)) {effective : Prop}
    (hc : Criterion (inertia q) Y effective) :
    Criterion (inertia q) (movePositive p h Y) effective := by
  subst R
  exact hc

theorem row_criterion (Y : Positive (Curve.localRep E p q) (𝓝)) {effective : Prop}
    (hc : Criterion (inertia q) Y effective)
    (hne : Curve.unramifiedAt E p q ≠ ⊥) :
    (Pos Y ⊓ Curve.unramifiedAt E p q = ⊥ ↔ effective) ∧
    (Pos Y = Curve.unramifiedAt E p q ↔ ¬ effective) := by
  let A := Local.Unramified.archiveEquiv (Curve.localRep E p q)
  have hu (x : Curve.classesAt E p q) :
      x ∈ Curve.unramifiedAt E p q ↔
        A x ∈ LinearMap.ker (AllPlaces.onSubgroup (Curve.localRep E p q) (𝓝) (inertia q)) := by
    rw [Curve.unramifiedAt,← Curve.local_inertia_eq]
    exact archive_unramified _ (Curve.local_constant E p q) x
  have hv (x : Curve.classesAt E p q) :
      x ∈ Pos Y ↔ A x ∈ LinearMap.range (FibreSubgroup.positiveMap Y) := archive_positive Y x
  have ht (h : effective) : Pos Y ⊓ Curve.unramifiedAt E p q = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply A.injective
    rw [map_zero]
    exact (Submodule.eq_bot_iff _).mp (hc.1 h) (A x) ⟨(hv x).mp hx.1,(hu x).mp hx.2⟩
  have he (h : ¬ effective) : Pos Y = Curve.unramifiedAt E p q := by
    ext x
    rw [hv,hu,hc.2 h]
  constructor
  · refine ⟨fun h => by_contra fun hn => hne ?_,ht⟩
    rwa [he hn,inf_idem] at h
  · refine ⟨fun h hn => hne ?_,he⟩
    have t := ht hn
    rwa [h,inf_idem] at t

variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

/-- The root-of-unity test, using the original projected marking. -/
def effective (k : ℕ) (f : GLoc q) : Prop :=
  (K.C.u ^ (α (North.loc q f)).toAdd.val)^(p.val^k) = 1

namespace Presentation
variable {E p d α} (D : Presentation E p d α) (hq : q ∈ MarkedData.active E p α)
  (odd : 3 ≤ p.val)

abbrev site (hq : q ∈ MarkedData.active E p α) : D.s :=
  ⟨q,active_supported E p d D.χ q ((D.active_iff q).mpr hq)⟩

/-- The geometric residual image at q, in the fixed ordinary local H¹. -/
def localImage (hq : q ∈ MarkedData.active E p α) :
    Submodule (ZMod p) (Curve.classesAt E p q) :=
  Pos (movePositive p (Higher.local_rep E p d D.hp D.good K D.χ q).symm
    (Higher.chartResidual E p d D.hp D.good K D.χ D.lc D.M (D.site q hq)))

theorem diagram_image (quiet : Set D.s) (hquiet : ∀ v ∈ quiet, Quiet E p v.val) :
    Pos (movePositive p (Higher.local_rep E p d D.hp D.good K D.χ q).symm
      ((Higher.diagram E p d D.hp D.good K D.χ D.lc D.M quiet).pos (D.site q hq))) =
    D.localImage q K hq := by
  have h : D.site q hq ∉ quiet := fun hv =>
    (MarkedData.quiet_width E p (hquiet _ hv)).not_gt hq.2.2
  rw [Higher.active_residual E p d D.hp D.good K D.χ D.lc D.M quiet _ h]
  rfl

variable {k : ℕ} (card : Nat.card (inertiaImage p d α q) = p.val^k) (f : GLoc q)
  (hf : Froben q f)

include D hq card hf in
theorem independent {f' : GLoc q} (hf' : Froben q f') :
    effective p q d K α k f' ↔ effective p q d K α k f := by
  have h := active_independent E p d K D.χ q ((D.active_iff q).mpr hq)
    ((D.image_card q).trans card) f hf hf'
  rw [D.label_eq,D.label_eq] at h
  exact h

include odd card hf in
theorem classify :
    (D.localImage q K hq ⊓ Curve.unramifiedAt E p q = ⊥ ↔ effective p q d K α k f) ∧
    (D.localImage q K hq = Curve.unramifiedAt E p q ↔ ¬ effective p q d K α k f) := by
  have h := active_effective E p d D.hp D.good K D.χ D.lc D.M ∅ (by simp) odd q
    ((D.active_iff q).mpr hq) ((D.image_card q).trans card) f hf
  rw [Higher.active_residual E p d D.hp D.good K D.χ D.lc D.M ∅ _ (by simp),D.label_eq] at h
  apply row_criterion E p q _ (move_criterion p q
    (Higher.local_rep E p d D.hp D.good K D.χ q).symm _ h)
  intro e
  have away : q ≠ p := fun he => hq.1 (Or.inl he)
  have good : Ramification.Good E q := by_contra fun hn => hq.1 (Or.inr hn)
  have hw := hq.2.2
  unfold MarkedData.width at hw
  rw [← Curve.unramified_good_frob E p q away good,e] at hw
  simp at hw

/-- One support and one restricted character work simultaneously. -/
def AllActive : Prop :=
  ∀ q (h : q ∈ MarkedData.active E p α),
    ∃ k, 0 < k ∧ k ≤ d+1 ∧ Nat.card (inertiaImage p d α q) = p.val^k ∧
      ∀ f : GLoc q, Froben q f →
        (D.localImage q K h ⊓ Curve.unramifiedAt E p q = ⊥ ↔ effective p q d K α k f) ∧
        (D.localImage q K h = Curve.unramifiedAt E p q ↔ ¬ effective p q d K α k f) ∧
        ∀ f' : GLoc q, Froben q f' → (effective p q d K α k f' ↔ effective p q d K α k f)

include odd in
theorem all_active : D.AllActive K := by
  intro q h
  obtain ⟨k,hk,hle,card⟩ := D.active_order q h
  refine ⟨k,hk,hle,card,?_⟩
  intro f hf
  have hc := D.classify q K h odd card f hf
  exact ⟨hc.1,hc.2,fun _ hf' => D.independent q K h card f hf hf'⟩

end Presentation

variable {G : Type} [CommGroup G] (m : MarkedData.Shape G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(d+1)))) (odd : 3 ≤ p.val)

include odd in
theorem marked_effective :
    ∃ D : Presentation E p d (ℓ.comp m.val), D.AllActive (Coef.standard p.val d) := by
  obtain ⟨D⟩ := marked_presentation E p d odd m ℓ
  exact ⟨D,D.all_active _ odd⟩

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.Presentation.classify
#print axioms ECPoints.PowerLocal.Presentation.all_active
#print axioms ECPoints.PowerLocal.marked_effective
