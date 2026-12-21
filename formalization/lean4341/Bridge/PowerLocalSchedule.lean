import Bridge.PowerDecisions
import Bridge.PowerStageProfile

/-!
# Recovering the Selmer history from the conductor schedule

The fixed places contain the bad primes and the active primes of
the seed. A selected place is outside this set, has positive projected
inertia degree and has width one. The schedule computes the successful
places from the factors preceding each test. This supplies all five
fields of RealizesHistory, including the converse for successful places.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4000
namespace ECPoints.PowerLocal.Schedule
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Global.NorthBridge MarkedData
open Selmer ResidualRows Module
open scoped Classical ECPoints.Tate

variable {p : Nat.Primes} {d : ℕ} {α : North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}
  {ι : Type} [Fintype ι] [LinearOrder ι] (S : Schedule p d α ι)
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (B : Set Nat.Primes)

/-- These are conditions on the seed, the selected positions and their
orders. No effectiveness decision is included. -/
structure Selection : Prop where
  old : ∀ q, bad E p q → q ∈ B
  fixed : ∀ q ∈ active E p S.seed, q ∈ B
  outside : ∀ i, S.place i ∉ B
  narrow : ∀ i, width E p (S.place i) = 1
  positive : ∀ i, 0 < S.degree i

/-- The places still masked by the unramified condition. -/
def remaining (J : Set ι) : Set Nat.Primes := S.place '' Jᶜ

/-- The opposite lines obtained after exposing the indices in J. -/
def successes (J : Set ι) : Set Nat.Primes := S.place '' {i | i ∈ J ∧ S.decision i}

theorem mem_remaining (J : Set ι) (i : ι) :
    S.place i ∈ S.remaining J ↔ i ∉ J :=
  ⟨fun ⟨_,h,e⟩ => S.distinct e ▸ h,fun h => ⟨i,h,rfl⟩⟩

theorem mem_successes (J : Set ι) (i : ι) :
    S.place i ∈ S.successes J ↔ i ∈ J ∧ S.decision i :=
  ⟨fun ⟨_,h,e⟩ => S.distinct e ▸ h,fun h => ⟨i,h,rfl⟩⟩

theorem selected_ramified (i : ι) (h : 0 < S.degree i) : ramified (S.place i) α := by
  by_contra hn
  have e : inertiaImage p d α (S.place i) = ⊥ := by
    apply (Subgroup.eq_bot_iff_forall _).mpr
    rintro _ ⟨g,hg,rfl⟩
    exact by_contra fun he => hn ⟨g,hg,he⟩
  have card := S.size i
  rw [e,Subgroup.card_bot] at card
  exact (one_lt_pow₀ p.property.one_lt h.ne').ne card

theorem off_schedule {q : Nat.Primes} (hq : q ∉ Set.range S.place)
    (g : GLoc q) (hg : g ∈ inertia q) :
    α (North.loc q g) = S.seed (North.loc q g) := by
  refine (DFunLike.congr_fun S.total (North.loc q g)).trans ?_
  exact S.portion_away Finset.univ hq g hg

variable {E B} (sel : S.Selection E B) (odd : 3 ≤ p.val)

include sel in
theorem selected_active (i : ι) : S.place i ∈ active E p α :=
  ⟨fun hb => sel.outside i (sel.old _ hb),S.selected_ramified i (sel.positive i),
    by rw [sel.narrow]; exact one_pos⟩

include sel in
theorem outside_fixed {q : Nat.Primes} (hq : q ∈ active E p α) (hb : q ∉ B) :
    q ∈ Set.range S.place := by
  by_contra hn
  refine hb (sel.fixed q ⟨hq.1,?_,hq.2.2⟩)
  obtain ⟨g,hg,he⟩ := hq.2.1
  exact ⟨g,hg,fun hz => he ((S.off_schedule hn g hg).trans hz)⟩

include sel odd in
theorem selected_line (i : ι) :
    localSpace E p (S.place i) d α =
      if S.decision i then oppositeLine E p (S.place i) else Curve.unramifiedAt E p (S.place i) := by
  have act := S.selected_active sel i
  have dec := S.decision_iff E odd i act
  split
  · next h => exact (oppositeLine_eq E p _ d α S.constant odd (dec.mp h) (sel.narrow i)).symm
  · next h => exact by_contra fun hn => h (dec.mpr ⟨act,hn⟩)

variable (γ : ∀ v ∈ B, GLoc v →* Multiplicative (ZMod (p.val^(d+1))))
  (agree : ∀ v (h : v ∈ B), γ v h = α.comp (North.loc v))

include sel odd agree in
theorem realizes (J : Set ι) :
    RealizesHistory E p d α (S.remaining J) B γ (S.successes J) := by
  refine ⟨sel.old,?_,agree,?_,?_⟩
  · rintro _ hb ⟨i,_,rfl⟩
    exact sel.outside i hb
  · intro q hb
    constructor
    · rintro ⟨i,⟨hi,h⟩,rfl⟩
      exact ⟨(S.decision_iff E odd i (S.selected_active sel i)).mp h,
        fun hm => (S.mem_remaining J i).mp hm hi⟩
    · rintro ⟨he,hm⟩
      obtain ⟨i,rfl⟩ := S.outside_fixed sel he.1 hb
      exact ⟨i,⟨by_contra fun hn => hm ((S.mem_remaining J i).mpr hn),
        (S.decision_iff E odd i (S.selected_active sel i)).mpr he⟩,rfl⟩
  · rintro _ ⟨i,_,rfl⟩
    exact sel.narrow i

include sel odd agree in
theorem history_stage (J : Set ι) :
    history E p d B γ (S.successes J) = stage E p d α (S.remaining J) :=
  history_eq E p d α S.constant odd _ _ _ _ (S.realizes sel odd γ agree J)

include sel odd agree in
theorem history_final :
    history E p d B γ (S.successes Set.univ) = Higher.tupleSel E p d (decoded p d α) := by
  rw [S.history_stage sel odd γ agree,remaining,Set.compl_univ,Set.image_empty,stage_end]

include sel odd agree in
theorem final_rank (D : Presentation E p d α) (K : Coef.Model p.val (p.val^(d+1)))
    (quiet : Set D.s) (hquiet : ∀ v ∈ quiet, Quiet E p v.val) :
    finrank (ZMod p) (history E p d B γ (S.successes Set.univ)) =
      finrank (ZMod p) (GlobalSelmer (Higher.diagram E p d D.hp D.good K D.χ D.lc D.M quiet)) := by
  rw [S.history_final sel odd γ agree,D.intrinsic_rank K quiet hquiet odd]

end ECPoints.PowerLocal.Schedule

#print axioms ECPoints.PowerLocal.Schedule.selected_line
#print axioms ECPoints.PowerLocal.Schedule.realizes
#print axioms ECPoints.PowerLocal.Schedule.history_final
#print axioms ECPoints.PowerLocal.Schedule.final_rank
