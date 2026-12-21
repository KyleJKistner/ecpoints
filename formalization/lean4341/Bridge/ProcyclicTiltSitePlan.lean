import Bridge.ProcyclicTiltSiteExterior

/-!
# One fixed width-one row attached to a first silent site
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ} {C : Subgroup G} (φ : ↥(MarkedSpace G X))
    (A : Box.Silent X (reduced S (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

local notation "f₀" => markFiber p S hp hG φ A
local notation "J₀" => activeSites E p S hp hG d π φ

variable (U : Set Nat.Primes) (l : List Nat.Primes)
local notation "I₀" => exterior p d π E S U (Subtype.val φ) hp

def plan : FixedRow p d π (Reading p (d+1) (I₀)) where
  I := (I₀)
  readout := Equiv.refl _
  C q := inertiaType φ.val q.val
  active := exterior_active p d π E S U hp hG φ.val
  c := c₃ E p + S.card * 2
  t := l.map (inertiaType φ.val)

local notation "P₀" => plan p d π E S hp hG φ U l
local notation "j₀" => select p d π E S hp hG φ U hb
local notation "r₀" => frobValues E p S hp hG d π φ

theorem same_order (y : A.Fiber)
    (slots : Slots p d π E S U ((f₀) y).val X l) :
    (P₀).t = l.map (inertiaType ((f₀) y).val) := by
  apply List.map_congr_left
  intro q hq
  have hw := (slots.test q hq).2
  exact type_eq p E S hp hG φ A y (slots.outside q hq) (by omega)

theorem observed (y : A.Fiber)
    (slots : Slots p d π E S U ((f₀) y).val X l) :
    (P₀).Observed E S hp ⟨X,(f₀) y⟩ U l ((j₀).read ((r₀) ((f₀) y))) := by
  refine ⟨slots,unchanged p d π E S hp hG hb φ A U y,?_,
    same_order p d π E S hp hG φ A U l y slots,fun _ => rfl⟩
  intro q
  have h : q.val ∈ (I₀) := q.property
  exact type_eq p E S hp hG φ A y (exterior_out p d π E S U hp φ.val h)
    ((mem_exterior p d π E S U hp φ.val).mp h).1.2.2

theorem observed_restored (ψ : ↥(Set.range (f₀)))
    (slots : Slots p d π E S U ψ.val.val X l) :
    (P₀).Observed E S hp ⟨X,ψ.val⟩ U l ((j₀).read ((r₀) ψ.val)) := by
  obtain ⟨ψ,y,rfl⟩ := ψ
  exact observed p d π E S hp hG hb φ A U l y slots

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.plan
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.same_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.observed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.observed_restored
