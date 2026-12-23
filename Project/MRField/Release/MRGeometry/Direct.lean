import MRField.LayerData
import MRField.Release.QADualityTateInput
import MRField.Release.QADualityActualCommute
import MRField.Release.Section8Simple

/-! # The two projections in the actual Tate representation

The input is exactly the host's ground-field Tate hypothesis. Each effective lattice maps into a simple image for this action.
No comparison basis occurs in the orbit argument. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200
namespace MRGeometry.Direct
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence
open Groups RSys MumfordTate AGp MRScout MRScout.Abelian MRScout.OrbitDepth
open MRField MRField.ChangeLattice QAInterp QADuality
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize

variable {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
    {A : SAV.AbVar K} {p a : ℕ} [hp : Fact p.Prime]
local notation "F" => Cyclo.L p a
local notation "G" => SAV.GK K
local notation "π" => Coeff.pi p a

theorem depth (e : (n → ℤ) ≃ₗ[ℤ] MRScout.Digits.L A) (C : Piece A p a)
    (E : Module.End F (n → F)) (sq : E * E = E)
    (read : Comparison.Represents p a e C E)
    (simple : Constituents.Simple (Comparison.Actual.model p a e) (LinearMap.range E))
    (u : ℕ) : ∃ d, concrete C d u := by
  refine projected_uniform C ?_ u
  exact @pointwise (Coeff.O p a) ↥C.lattice G G
    inferInstance inferInstance inferInstance inferInstance p a hp (n → F) inferInstance inferInstance
    (Comparison.Actual.model p a e) _ π (fun g => C.representation g) (chart e C) (C.finite 1)
    (OrbitDepth.faithful e C) (Coeff.e p a) (Coeff.ramified p a).symm.dvd
    (Coeff.z p a) (chart_translate e C) (reads_scalars e C) simple
    (fun x => (read.preimage sq x.val).mp x.property)
    (fun g x => ⟨g,(Comparison.Actual.at_point p a e g x.val).symm⟩)

variable (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral)
local notation "φ" => Betti.marked A m hi p a

variable {m hi} (D : Betti.TateInput A m hi p) (S : Betti.ActualSplitting A m hi p a)
    (B : Polarization A K)

def projected (i : S.I) := Constituents.System.projection B.emb S B.positive i
local notation "P" => projected S B
local notation "κ" => evaluate A p a K
local notation "σ" => Dagger.adjoint (p := p) (a := a) B.emb B.positive
local notation "inj" => Comparison.evaluate_injective p a m hi

include D in
theorem paired (u : ℕ) : ∃ d, ∀ i : S.I, ∀ b : Bool, concrete (Choice.side P i b) d u := by
  have one (j : S.I × Bool) : ∃ d, concrete (Choice.side P j.1 j.2) d u := by
    rcases j with ⟨i,b⟩
    cases b
    · refine depth (m.int hi) (P i).direct (φ (S.element i)) ?_ ?_ (S.simple i) u
      · rw [← map_mul,(S.square i).eq]
      · exact Comparison.represents_of_agrees (z := κ (S.element i))
          (Comparison.evaluate_action p a m hi _) (P i).scaled
    · have hs := Constituents.adjoint_simple φ σ (D.extended_semisimple a)
        (Betti.faithful A m hi F) (D.extended_commutant a)
        (Comparison.Actual.commutes p a m hi)
        (Dagger.map_zero B.emb B.positive inj) (Dagger.reverse_mul B.emb B.positive inj)
        (Dagger.involutive B.emb B.positive inj) (S.square i) (S.simple i)
      refine depth (m.int hi) (P i).opposite (φ (σ (S.element i))) ?_ ?_ hs u
      · rw [← map_mul,← Dagger.reverse_mul B.emb B.positive inj,(S.square i).eq]
      · exact Comparison.represents_of_agrees (z := κ (σ (S.element i)))
          (Comparison.evaluate_action p a m hi _)
          (Dagger.scaled B.emb B.positive (S.element i) (P i))
  choose d hd using one
  obtain ⟨t,ht⟩ := (Set.finite_range d).bddAbove
  exact ⟨t,fun i b => concrete.more _ (hd (i,b)) (ht (Set.mem_range_self (i,b)))⟩

include D in
theorem layer : ∃ L : ConstituentsAt A p a, L.B = B := by
  let T := D.family a
  exact ⟨{ B := B, I := T.I, elem := T.image K, proj := projected T B,
           belongs := T.image_mem, total := T.image_sum, orbit := paired D T B },rfl⟩

include D in
theorem all_layers :
    ∃ (B : Polarization A K) (C : ∀ b, ConstituentsAt A p b), ∀ b, (C b).B = B := by
  obtain ⟨B⟩ := polarization (K := K) A
  choose C h using fun b => layer (a := b) D B
  exact ⟨B,C,h⟩

end MRGeometry.Direct
#print axioms MRGeometry.Direct.depth
#print axioms MRGeometry.Direct.paired
#print axioms MRGeometry.Direct.layer
#print axioms MRGeometry.Direct.all_layers
