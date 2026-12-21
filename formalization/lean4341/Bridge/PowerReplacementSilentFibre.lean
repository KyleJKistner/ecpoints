import Bridge.PowerReplacementSilentSites

/-!
# A full-mark atom is a single translated pivot test

All lifts in each selected cyclic subgroup occur. At a fixed
projected core, their product contributes a constant multiplicity.
This statement counts pairs of conductor labels, including the
generator at the silent position.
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

private def fixedCore {C L U : Type} {V : C → Type} (f : ∀ c, U → V c) (c : C) (z : V c) :
    {t : C × L × U // (⟨t.1,f t.1 t.2.2⟩ : Σ s, V s) = ⟨c,z⟩} ≃
      L × {u : U // f c u = z} := by
  let g : L × {u : U // f c u = z} →
      {t : C × L × U // (⟨t.1,f t.1 t.2.2⟩ : Σ s, V s) = ⟨c,z⟩} :=
    fun a => ⟨(c,a.1,a.2.val),congrArg (Sigma.mk c) a.2.property⟩
  refine (Equiv.ofBijective g ⟨?_,?_⟩).symm
  · intro a b h
    have e : (c,a.1,a.2.val) = (c,b.1,b.2.val) := congrArg Subtype.val h
    exact Prod.ext (congrArg (fun t => t.2.1) e) (Subtype.ext (congrArg (fun t => t.2.2) e))
  · rintro ⟨⟨s,l,u⟩,e⟩
    have he : s = c := congrArg Sigma.fst e
    subst s
    have h : f c u = z := eq_of_heq (Sigma.mk.inj e).2
    exact ⟨(l,⟨u,h⟩),rfl⟩

namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)

def encode : P.Draw y odd ≃
    (J.model y odd).A.Core × (J.lift y odd).Extra × P.Pair :=
  (Equiv.prodCongr
    ((Equiv.prodCongr (Equiv.refl _) (J.lift y odd).decompose).trans
      (Equiv.prodAssoc _ _ _).symm) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

def outcome (x : P.Draw y odd) : J.Table y odd :=
  ⟨P.core y odd x,P.result y odd (P.core y odd x) x.2⟩

variable (c : (J.model y odd).A.Core)
  (z : (J.model y odd).A.Values (J.model y odd).I c)

def fibre :
    {x : P.Draw y odd // P.outcome y odd x = ⟨c,z⟩} ≃
      (J.lift y odd).Extra × {u : P.Pair // P.result y odd c u = z} :=
  ((P.encode y odd).subtypeEquiv
    (q := fun t : (J.model y odd).A.Core × (J.lift y odd).Extra × P.Pair =>
      (⟨t.1,P.result y odd t.1 t.2.2⟩ : (J.model y odd).A.Marked (J.model y odd).A.base.kept) = ⟨c,z⟩)
    (fun _ => Iff.rfl)).trans (fixedCore
      (V := (J.model y odd).A.Values (J.model y odd).A.base.kept) (P.result y odd) c z)

def pivotCount (b : (J.model y odd).A.Values (J.model y odd).I c) : ℕ :=
  Nat.card {u : P.Pair // P.shift y odd c u = b}

def target : (J.model y odd).A.Values (J.model y odd).I c ≃
    (J.model y odd).A.Values (J.model y odd).I c :=
  Equiv.mulLeft (origin (J := J) y odd c)⁻¹

theorem atom_count :
    Nat.card {x : P.Draw y odd // P.outcome y odd x = ⟨c,z⟩} =
      Fintype.card (J.lift y odd).Extra *
        P.pivotCount y odd c (target (J := J) y odd c z) := by
  rw [Nat.card_congr (P.fibre y odd c z),Nat.card_prod,Nat.card_eq_fintype_card]
  exact congrArg (_ * ·) (Nat.card_congr (Equiv.subtypeEquivRight
    (fun u => P.result_eq_iff y odd c u z)))

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.fibre
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.atom_count
