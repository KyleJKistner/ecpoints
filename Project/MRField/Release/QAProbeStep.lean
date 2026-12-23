import MRField.Release.QAProbeOldRule
import MRField.Release.QAProbeAcceptance

/-! A grid whose flags use old tags and whose joint observation uses
the installed report supplies the actual host GridData. With the local
corner comparison this yields StepData. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6800
namespace QAProbe
open MRField MRField.Sampling MRField.Phase MRField.Arrays QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open MRChecks.Layout MRChecks.Directions MRChecks.Tags MRChecks.Relabel
open Panel Record
open scoped Classical

namespace ReadingPlan
variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b ε : ℝ} {J : ℕ} {A : SAV.AbVar k}
  {T : Series s c (atLayer A p t (m+1)) a b J ε}
  {Γ Λ : Type} {W : Plan p l Λ}
  (P : ReadingPlan A m t W)
  (D : T.Family l) (he : 0 < ε) (hn : 1 < p^(m+1)) (M : ℕ → Fin l → Catalogue K)
  [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]
  (code : Question W ↪ ℕ) (r : (D.rich he hn (menus D M)).Program Γ Λ)

  [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W] [Finite Λ]

open MRChecks.ReadStep MRChecks.Patterns MRChecks.Predicate MeasureTheory
open scoped MeasureTheory
variable {q u : Vertex (Fin l)} {I : Finset (Fin l)}
  {g : Filter ℕ} {θ : ProbabilityMeasure (Records l Γ Λ)}
  {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
  {base goal : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
  {R : Cut A' q base} (fr : Frame R.aux q I)

abbrev gridsAt (u : Vertex (Fin l)) :=
  MRChecks.Observed.Grid ((D.rich he hn (menus D M)).law r) g
    (flags l Γ Λ) R
    (⋂ H, moved q u (I.erase fr.z) H ⁻¹' MRChecks.Patch.test R.event q fr.a (old fr)) W

variable (hs : badPlaces A p ⊆ s.S) (hr : P.Recorded D he hn M code r)
  (hz : P.z = fr.z) (ho : P.o = fr.o) (eq : W.J = I.erase fr.z)
  (win : wins W (MRChecks.Patterns.seen (flags l Γ Λ) R))

include hs hr hz eq win in
theorem grid (hu : ∀ i, fr.a i ≠ u i)
    {G : gridsAt (W := W) (g := g) D he hn M r fr u}
    (fit : Fits code (P.gridTags q fr.a u) G) :
    D.GridData he hn (menus D M) r (flags l Γ Λ) R g fr W
      (phase code (P.queries q fr.a) 0) (mask (P.queries q fr.a)) u := by
  have old_rule := P.rule D he hn M code r q fr.a u hs hr fr.diff hu
    (E := MRChecks.Observed.eligible G) (Ω := MRChecks.Observed.observed G)
    (fun _ h => fit.accepted win h)
  have skip : (fr.z,q fr.z) ∉ mask (P.gridTags q fr.a u) := by
    rw [← hz]
    exact misses_z _ _ _ _ _ _ P.z_out (fr.diff P.z)
  have fresh : (fr.z,q fr.z) ∈ mask (P.queries q fr.a) := by
    rw [← hz]; exact fresh_mem _ _ _ _ _
  have anc : (fr.z,fr.a fr.z) ∈ mask (P.queries q fr.a) := by
    rw [← hz]; exact anchor_mem _ _ _ _ _
  rw [hz] at old_rule
  exact gridData D he hn M r fr eq G skip fit.test fresh anc old_rule

/-- The only fields left here are the surface witness from §6 and the
old observation diagrams. No sampling, phase or Probe field is assumed. -/
def stepData (hs : badPlaces A p ⊆ s.S) (hr : P.Recorded D he hn M code r)
    (hz : P.z = fr.z) (ho : P.o = fr.o) (eq : W.J = I.erase fr.z)
    (win : wins W (MRChecks.Patterns.seen (flags l Γ Λ) R))
    (surface : MRChecks.Surface.Samples fr R ((D.rich he hn (menus D M)).law r) g p
      (flags l Γ Λ) (goal q) (phase code (P.queries q fr.a) 0))
    (copies : ∀ u, (∀ i, q i ≠ u i) → Disjoint (keep fr ∪ mask (P.queries q fr.a)) (tags u) →
      ∃ G : gridsAt (W := W) (g := g) D he hn M r fr u, Fits code (P.gridTags q fr.a u) G) :
    D.StepData he hn (menus D M) r (flags l Γ Λ) R g goal fr W where
  F := phase code (P.queries q fr.a) 0
  S := mask (P.queries q fr.a)
  skip := by
    rw [← ho]
    exact misses_o _ _ _ _ _ P.o_out P.diff (fr.diff P.o)
  mask := phase_test _ _ _
  surface := surface
  grids u ne dis := by
    obtain ⟨G,fit⟩ := copies u ne dis
    exact P.grid D he hn M code r fr hs hr hz eq win (spare fr dis) fit

end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.grid
#print axioms QAProbe.ReadingPlan.stepData
