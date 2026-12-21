import Bridge.ProcyclicSizes
import Bridge.ProcyclicOpenField
import Bridge.ScalarCounts

/-!
# ScalarCounts on the actual restricted Galois group

At an open subgroup contained in the kernel of the Tate character
the associated field contains μ_p. Its absolute degree is twice its
number of complex places. The class-group term cancels in the two
exponents computed on that field. Over the rational base this is
exactly the index formula of Bridge.ScalarCounts.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6000
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh
open Cyclic Module
open scoped Topology

section General
variable {K : IntermediateField ℚ ℂ} [NumberField K]
  (S : Set (FinPlace K)) {p : ℕ}
  (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

/-- The same Tate action as a homomorphism to units. -/
def unitTate (p : ℕ) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) :
    GKS S →* (ZMod p)ˣ := (quotientTate S p away).toHomUnits

theorem unitTate_val (g : GKS S) : (unitTate S p away g).val = quotientTate S p away g := rfl

variable (w : GKS S →* (ZMod p)ˣ)
  (agree : ∀ g, (w g).val = quotientTate S p away g)

include agree

theorem unit_lc : IsLocallyConstant w := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  exact (quotientTate_lc S away g).mono fun h e =>
    Units.ext ((agree h).trans (e.trans (agree g).symm))

theorem field_fixed {U : Subgroup (GKS S)} (hw : U ≤ w.ker)
    {L : IntermediateField ℚ ℂ} (hKL : K ≤ L)
    (he : GKrel K L = U.comap (QuotientGroup.mk' (ramKernel S))) :
    ∀ g : GK L, tateLine L p g = 1 := by
  intro g
  let i : GK K := Subgroup.inclusion (GK_antitone hKL) g
  let q := QuotientGroup.mk' (ramKernel S)
  have h : q i ∈ U := open_mem hKL he g
  have e := congrArg Units.val (MonoidHom.mem_ker.mp (hw h))
  exact (agree (q i)).symm.trans e

variable [Fact p.Prime]

/-- Relative form of the counts, with the absolute degree factor
retained. The support need not be a set of rational primes. -/
theorem open_sizes (odd : 2 < p) (hs : S.Finite) (U : Subgroup (GKS S))
    (op : IsOpen (U : Set (GKS S))) (hw : U ≤ w.ker) :
    ∃ a r : ℕ, finrank ℚ K * U.index = 2*r ∧
      Nat.card (Z (trivR (ZMod p) U)) = p^(a+r+1) ∧
      Nat.card (H (trivR (ZMod p) U)) = p^a := by
  obtain ⟨L,hL,hKL,he⟩ := exists_relative U op
  rw [← relative_degree hKL he]
  exact sizes (upstairs S hKL) (upstairs_away S hKL away) odd
    (upstairs_finite hKL hs) (field_fixed S away w agree hw hKL he) (openEquiv hKL he)

end General

section Rational
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
attribute [local instance] factInterp

variable {p : Nat.Primes}
  (S : Set (FinPlace (⊥ : IntermediateField ℚ ℂ)))
  (away : ∀ v ∉ S, ¬v.resPrime.val ∣ p.val)
  (odd : 2 < p.val) (hs : S.Finite)
include odd hs

/-- The exact count input for the OAI permutation argument, at the
original rational support, for any unit-valued presentation. -/
theorem scalarCounts (w : GKS S →* (ZMod p)ˣ)
    (agree : ∀ g, (w g).val = quotientTate S p.val away g) :
    ScalarCounts p w := by
  apply ScalarCounts.of_sizes (unit_lc S away w agree)
  intro U op hw
  have h := open_sizes S away w agree odd hs U op hw
  rw [IntermediateField.finrank_bot,one_mul] at h
  exact h

theorem scalarCounts_tate : ScalarCounts p (unitTate S p.val away) :=
  scalarCounts S away odd hs _ (unitTate_val S away)

end Rational
end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.open_sizes
#print axioms ECPoints.Global.Procyclic.Defect.scalarCounts
#print axioms ECPoints.Global.Procyclic.Defect.scalarCounts_tate
