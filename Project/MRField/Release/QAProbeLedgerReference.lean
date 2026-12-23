import MRField.Release.QAProbeLedgerExtra
import MRField.Release.QAProbeNativeVertices
import MRField.Release.QAProbeReceipt

/-! The reference in the guarded poll agrees with the primitive
on the shifted actual face. The equality uses just the one-step
enlargement at the extra direction of the old anchor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200
namespace QAProbe.Ledger
open MRField MRField.Sampling MRField.Phase QAInterp MRField.ChangeLattice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical
open QAProbe.Native QAProbe.Panel MRChecks.Power
attribute [local instance 5000] pieceAdd pieceModule

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
open MRField.Sampling.Series.Window
variable {I : Type} {q n B : ℕ} (P : I → Bool → QADuality.Piece A p t)
    {w : I} (d : trials P l q n B w) (T : d.Test p)
local notation "D₀" => modules P l q n w
local notation "c₀" => offset (P w) q d.c false
local notation "c₁" => offset (P w) q d.c true
variable (view : d.View) (u v : F.Vertex)
local notation "W₀" => view.plan T
local notation "D" => design F P d T view
local notation "G₀" => GK (Arch.number k)

theorem move_sites :
    (D).sites (Panel.face F u v {view.o}) v = (D).sites u v := by
  ext w
  refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
  have fixed (i : Fin l) (hi : i ≠ (D).o) : Panel.face F u v {view.o} i = u i :=
    ite_eq_right (show i ∉ ({view.o} : Finset (Fin l)) from fun hm => hi (mem_singleton.mp hm))
  constructor <;> rintro ⟨i,hz,ho,e⟩
  · exact ⟨i,hz,ho,(congrArg F.prime (fixed i ho)).symm.trans e⟩
  exact ⟨i,hz,ho,(congrArg F.prime (fixed i ho)).trans e⟩

theorem move_reading (fit : Extra F P d T view u v) :
    (D).reading (Panel.face F u v {view.o}) v = (D).reading u v := by
  rw [Design.reading,Design.reading,move_sites F P d T view u v]
  exact primitive_eq W₀ (displaced F P d T view u v fit)

open MRField.Arrays QAProbe.Record QAProbe.ReadingPlan MRChecks.Tags
variable (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (q₀ a₀ : MRChecks.Tags.Vertex (Fin l)) (draws : Options (decorated F hn M))

local notation "cols" => Design.columns (design F P d T view) hn M q₀ a₀ q₀ draws
local notation "hi" => QAProbe.ReadingPlan.upper F hn M q₀ draws
local notation "lo" => Design.lower (design F P d T view) hn M q₀ a₀ draws

theorem reference (extra : Extra F P d T view (cols 0) hi) :
    (D).refAt hn M q₀ a₀ draws = (D).reading lo hi := by
  rw [(D).reference hn M q₀ a₀ q₀ draws,← move_reading F P d T view (cols 0) hi extra]
  rw [show view.o = (D).o from rfl,(D).actual_lower hn M q₀ a₀ q₀ draws]

local notation "w₀" => draws view.z (a₀ view.z)
local notation "w₁" => draws view.z (q₀ view.z)

theorem phase_of_equal {Γ : Type} (code : Question W₀ ↪ ℕ)
    (marking : Marking (decorated F hn M) Γ (Alphabet P q n))
    (event : (∀ i, decorated F hn M i) → Prop)
    (stored : Stores code ((D).poll hn M (admissible F P d T view)) marking)
    (extra : Extra F P d T view (cols 0) hi)
    (eq : (D).reading lo hi (liftAt F hn M view.z w₁) =
      (D).reading lo hi (liftAt F hn M view.z w₀)) :
    (marking.rules event).record draws ∈
      phase code (phaseTags (W₀).J view.z view.o q₀ a₀) 0 := by
  apply ((D).poll_zero hn M _ code marking event stored q₀ a₀ draws).mp
  rw [reference F P d T view hn M q₀ a₀ draws extra]
  exact eq

end QAProbe.Ledger
#print axioms QAProbe.Ledger.move_sites
#print axioms QAProbe.Ledger.move_reading
#print axioms QAProbe.Ledger.reference
#print axioms QAProbe.Ledger.phase_of_equal
