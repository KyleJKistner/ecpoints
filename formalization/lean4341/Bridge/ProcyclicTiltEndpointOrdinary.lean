import Bridge.ProcyclicTiltEndpointComparison
import Bridge.ProcyclicTiltEndpointResult

/-!
# The entire marked width-one reduction in ordinary prime counts
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval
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
local notation "D₂" => Tilt.Record.block p d π E S hp hG hb (X := X) K
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "P₃" => Schedule.place (R₃)

open ECPoints.Drift
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val))) (i : Fin K.m)
local notation "A₅" => assignment p d π E S hp hG hb K
local notation "F₃" => Slot.factor p d π E S X K
local notation "e₄" => rectangle p d π E S hp hG hb K x ready
local notation "U₅" => choices p d π E S X K i
local notation "Z₅" => prefixCell p d π E S hp hG hb K x i
local notation "D₅" => OptionAt p d π E S X K
local notation "k₃" => Pivot.degree p d π (K.C i)
local notation "ξ₃" => Schedule.prior (R₃) i

local notation "a₈" => Intervals.a X (K.band i)
local notation "b₈" => Intervals.b X (K.band i)
local notation "C₈" => ((Finset.card (insert p S)) : ℝ)
local notation "θ₈" => probability p d π (K.C i)

open ECPoints.Curve.Record (Cycle classes)
variable {D c M : ℝ}

/-- The ordinary-center estimates need only the marked labels on this
actual record and one independent pair when available. -/
def Plain (D c M : ℝ) : Prop :=
  Comparison p d π E S X K i (Slot.hit p d (k₃) (ξ₃))
    primeMass (θ₈) D c M ∧
  (2 ≤ (H₂).height i.val x → ∃ (w : (H₂).Witness i x) (z : Fin 2 → Cycle E p),
    classes E p z = w.pair ∧
      Comparison p d π E S X K i (Slot.pairHit p d E (k₃) (ξ₃) z)
        primeMass ((θ₈) / (p.val:ℚ)^2) D c M)

include ready in
theorem plain (th : Thin.all_occupied X (r₃))
    (h : Plain p d π E S hp hG hb K x i D c M) :
    Checked p d π E S hp hG hb K x i D c M 1 := by
  have idx := Slot.band_index p d π E S hp hG hb K x i
  have thin := th _ (occupied p d π E S hp hG hb K x i)
  refine ⟨of_ordinary p d π E S X K i _ _ ready.large idx thin h.1,fun high => ?_⟩
  obtain ⟨w,z,hz,comp⟩ := h.2 high
  exact ⟨w,z,hz,of_ordinary p d π E S X K i _ _ ready.large idx thin comp⟩

open ECPoints.Conductor.Primitive ECPoints.Global.RelativeVariety

/-- No moving interval is tested unless it is occupied by the given draw. -/
def OrdinaryFailure (C : Subgroup G) (δ D c M X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  let _ := Tilt.Record.sample p hp hG X
  GoodSample E p S hp hG d π δ C X φ ∧
    Thin.all_occupied X (reduced S (markedCoordinates p hp hG φ)) ∧
    ∃ i, ¬Plain p d π E S hp hG hb (readKey p d π E S hp hG hb φ)
      (own p d π E S hp hG hb φ) i D c M

theorem regular (C : Subgroup G) (δ : ℝ)
    (h : rare (OrdinaryFailure p d π E S hp hG hb C δ D c M)) :
    rare (Failure p d π E S hp hG hb C δ D c M 1) := by
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun Y =>
    @Finite.of_fintype _ (Tilt.Record.sample p hp hG Y)
  apply h.subset
  intro Y φ
  let _ := Tilt.Record.sample p hp hG Y
  rintro ⟨hg,th,i,bad⟩
  exact ⟨hg,th,i,fun u => bad (plain p d π E S hp hG hb (readKey p d π E S hp hG hb φ)
    (own p d π E S hp hG hb φ) hg.1 i th u)⟩

theorem ordinary [Nontrivial G] (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom) :
    ∃ C ∈ cyclicSubgroups G, C.map π = ⊤ ∧
    ∃ n : ℕ, Nat.card C = p.val^(n+1) ∧ d+1 ≤ n+1 ∧
    ∀ δ c₀ M₀ γ₀ : ℝ, 0 < δ → 0 < c₀ → c₀ ≤ 1/2 → 0 ≤ M₀ → 0 < γ₀ →
      rare (EndpointFailure E p S hp hG d π C n δ c₀ M₀ γ₀) →
      ∀ D c M : ℝ, 0 < D → 0 < c → c ≤ 1/2 → 0 ≤ M →
      rare (OrdinaryFailure p d π E S hp hG hb C δ D c M) →
      TightAt π (family E p d hp π) := by
  obtain ⟨C,hC,full,n,hn,hk,th⟩ := both p d π E S hp hG hb sur hi hf
  refine ⟨C,hC,full,n,hn,hk,?_⟩
  intro δ c₀ M₀ γ₀ hδ hc₀ hc₁ hM₀ hγ₀ silent D c M hD hc hc' hM fail
  exact th δ c₀ M₀ γ₀ hδ hc₀ hc₁ hM₀ hγ₀ silent D c M 1 hD hc hc' hM one_pos
    (regular p d π E S hp hG hb C δ fail)

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.Plain
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.plain
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.OrdinaryFailure
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.regular
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Interval.ordinary
