import Bridge.PowerReplacementSilentPattern

/-!
# Equal interval patterns have equal or disjoint cells

If two such cells share even one mark, their unchanged inertia
outside all the varying regions is the same. Copying the variable
generators now recovers every other mark in both directions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand

variable {k : ℕ} {K : ConductorBands E k ℓ} (P : J.SilentBand) (Q : K.SilentBand)

namespace Pattern
variable {P Q} (h : P.Pattern Q) [Fintype G] {a b : ℕ} {Y Z : ℝ}
  (y : Tame.Coordinates p a G Y) (z : Tame.Coordinates p b G Z)
  (odd : 3 ≤ p.val)


variable (u : Q.Draw z odd)
  {x : P.Draw y odd} {w : Q.Draw z odd}
  (shared : P.assembled y odd x = Q.assembled z odd w)

include shared in
theorem unchanged {q : Nat.Primes} (hq : P.beyond q) (g : GLoc q) (hg : g ∈ inertia q) :
    P.assembled y odd (h.copy y z odd u) (North.loc q g) =
      Q.assembled z odd u (North.loc q g) := by
  rw [P.fixed_inertia y odd _ hq g hg, ← P.fixed_inertia y odd x hq g hg, shared,
    Q.fixed_inertia z odd w (h.beyond hq) g hg, Q.fixed_inertia z odd u (h.beyond hq) g hg]

include shared in
theorem read (q : Nat.Primes) :
    Tame.read (P.assembled y odd (h.copy y z odd u)) q =
      Tame.read (Q.assembled z odd u) q := by
  by_cases hs : q ∈ P.slots
  · rw [P.read_in_slots y odd _ hs,Q.read_in_slots z odd u (h.slots ▸ hs)]
    rfl
  by_cases hu : ∃ i, q ∈ (J.band i).primes
  · obtain ⟨i,hi⟩ := hu
    rw [P.read_in_band y odd _ i hi,Q.read_in_band z odd u (h.index i) (h.primes i ▸ hi)]
    rfl
  exact h.unchanged y z odd u shared ⟨hs,not_exists.mp hu⟩ _ (Tame.lift_mem q)

include shared in
theorem copy_eq (hG : IsPGroup p.val G) :
    P.assembled y odd (h.copy y z odd u) = Q.assembled z odd u := by
  refine Patching.determined _ _ (P.assembled_lc y odd _) (Q.assembled_lc z odd _) ?_
  intro q g hg
  by_cases hp : q = p
  · subst q
    exact h.unchanged y z odd u shared P.wild_beyond g hg
  exact Tame.same_on_inertia p q hp hG (P.assembled_lc y odd _) (Q.assembled_lc z odd _)
    (h.read y z odd u shared q) g hg

include h shared in
theorem cell_eq (hG : IsPGroup p.val G) (X : ℝ) : P.keep y odd X = Q.keep z odd X := by
  funext φ
  apply propext
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨h.symm.copy z y odd v,(h.symm.copy_eq z y odd v shared.symm hG).trans hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨h.copy y z odd v,(h.copy_eq y z odd v shared hG).trans hv⟩

end Pattern

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Pattern.copy_eq
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Pattern.cell_eq
