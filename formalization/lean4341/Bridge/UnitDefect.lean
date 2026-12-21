import Bridge.RegularLattice
import Bridge.UnitTorsion
import Bridge.UnitRanks

/-!
# Euler characteristic from the equivariant Kummer calculation

For a finite quotient of order prime to p, the unit lattice contributes
a regular term and an invariant term. Passing to the full multiplicative
group adds one Tate line. We account for each of the three terms.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 5000

namespace ECPoints.Local.Classes
open OAI.NumberTheory.Transcendence Arith LocalCoh Arith.Local
open Representation Function Module
open ECPoints.Lattice

variable {p : ℕ} [Fact p.Prime] (N : Subgroup (GQp p)) [N.Normal]
  (op : IsOpen (N : Set (GQp p))) (t : N ≤ (tate p).ker)
  {W : Type} [AddCommGroup W] [Module (ZMod p) W]
  (ρ : Representation (ZMod p) (GQp p ⧸ N) W)
local notation "k" => ZMod p
local notation "Q" => GQp p ⧸ N
local notation "T" => QuotientGroup.lift N (tate p) t
local notation "X" => QuotientGroup.lift N _ (Euler.twisted_trivial N (tate p) t)

include op in
theorem count (hi : ¬ p ∣ N.index) :
    Nat.card (IntertwiningMap X ρ) =
      Nat.card ρ.invariants * Nat.card W * Nat.card (IntertwiningMap T ρ) := by
  have : Finite Q := N.quotient_finite_of_isOpen op
  have hp : ¬ p ∣ Nat.card Q := by rwa [Subgroup.index_eq_card] at hi
  obtain ⟨f,hf,idx,he⟩ := Lattice.exists_lattice N op
  rw [unit_count N op t ρ,torsion_count N op t ρ,← Regular.card_EH]
  exact card_EH_of_finiteIndex (Regular.action p Q) (Lattice.unitHom N op) ρ f hf
    (fun g x => (he g x).symm) (Regular.no_torsion p Q) hp

variable [Finite W]

include op in
theorem dimension (hi : ¬ p ∣ N.index) :
    finrank k (IntertwiningMap ρ X) =
      finrank k ρ.invariants + finrank k W + finrank k (IntertwiningMap ρ T) := by
  have : Finite Q := N.quotient_finite_of_isOpen op
  let _ := Fintype.ofFinite Q
  have hp : (Fintype.card Q : k) ≠ 0 := by
    rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card] at hi
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp hi
  have := finite_X N op t
  rw [Multiplicity.symmetry ρ X hp,Multiplicity.symmetry ρ T hp]
  have e := count N op t ρ hi
  rw [Module.natCard_eq_pow_finrank (K := k),Module.natCard_eq_pow_finrank (K := k)
    (V := ρ.invariants),Module.natCard_eq_pow_finrank (K := k) (V := W),
    Module.natCard_eq_pow_finrank (K := k) (V := IntertwiningMap T ρ),
    ← pow_add,← pow_add,Nat.card_zmod] at e
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt e

end ECPoints.Local.Classes
#print axioms ECPoints.Local.Classes.dimension
