import Bridge.PowerReplacementSilentReadout

/-!
# Moving a draw between two descriptions of the same intervals

The equality of subgroup types is in the full abelian group, so
each copy preserves the kernel part of the inertia generators.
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

structure Pattern : Prop where
  slots : P.slots = Q.slots
  sub : P.sub = Q.sub
  left : ∀ i, ∃ j, (J.band i).primes = (K.band j).primes ∧ J.sub i = K.sub j
  right : ∀ j, ∃ i, (K.band j).primes = (J.band i).primes ∧ K.sub j = J.sub i

namespace Pattern
variable {P Q} (h : P.Pattern Q) [Fintype G] {a b : ℕ} {Y Z : ℝ}
  (y : Tame.Coordinates p a G Y) (z : Tame.Coordinates p b G Z)
  (odd : 3 ≤ p.val)


omit [Fintype G] in
include h in
theorem symm : Q.Pattern P := ⟨h.slots.symm,h.sub.symm,h.right,h.left⟩

omit [Fintype G] in
include h in
theorem beyond {q : Nat.Primes} (hq : P.beyond q) : Q.beyond q := by
  refine ⟨fun he => hq.1 (h.slots.symm ▸ he),fun j hj => ?_⟩
  obtain ⟨i,hi,_⟩ := h.right j
  exact hq.2 i (hi ▸ hj)

def index (h : P.Pattern Q) (i : Fin m) : Fin k := (h.left i).choose

omit [Fintype G] in
theorem primes (i : Fin m) : (J.band i).primes = (K.band (h.index i)).primes :=
  (h.left i).choose_spec.1

omit [Fintype G] in
theorem subgroup (i : Fin m) : J.sub i = K.sub (h.index i) :=
  (h.left i).choose_spec.2

variable (u : Q.Draw z odd)

theorem eligible (i : Fin m) :
    (u.1.1 (h.index i)).val ∈ ((J.model y odd).A.panel i).band.eligible
        ((J.model y odd).A.panel i).K := by
  apply ((J.lift y odd).eligible_iff i _).mpr
  change _ ∈ (J.band i).primes ∧ _ ∧ Nat.card (J.sub i) ∣ _
  rw [h.primes i,h.subgroup i]
  exact ((K.lift z odd).eligible_iff (h.index i) _).mp (u.1.1 _).property

include h in
theorem silent : u.2.1.val ∈ P.primes := by
  rw [SilentBand.primes,h.slots,h.sub]
  exact u.2.1.property

def copy (h : P.Pattern Q) : P.Draw y odd :=
  ((fun i => ⟨(u.1.1 (h.index i)).val,h.eligible y z odd u i⟩,
    fun i => ⟨(u.1.2 (h.index i)).val,(u.1.2 (h.index i)).property.trans (h.subgroup i).symm⟩),
    (⟨u.2.1.val,h.silent z odd u⟩,⟨u.2.2.val,u.2.2.property.trans h.sub.symm⟩))

end Pattern

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Pattern.copy
