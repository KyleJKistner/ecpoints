import MRField.Release.QAProbeWorkingReport
import MRField.Release.QAProbeWorkingAgree
import MRField.Release.QAProbeMarkedCorner
import MRField.Release.QAProbeAcceptance

/-! The face value in the actual marking. A nonempty entry is
precisely the set of pairs at the same Galois element, after the
integral lift in both final lattices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 6400
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase MRField.Arrays QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Tags MRChecks.Relabel
open Panel Record
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Γ Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)


open QAProbe.ReadingPlan
namespace Sheets
variable {S : Shape A m t W} (T : Sheets S) (F : r.Panel e.event) (E : ByOption F)
     (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)

local notation "D" => T.design F E

def readings (I : Finset (Fin l)) (u w : F.Vertex) : Set (Value W) :=
  {x | T.Fits F u w I ∧ ∃ g, (D).val u w g I = x}

theorem readings_agree (I : Finset (Fin l)) (u v w : F.Vertex)
    (same : ∀ i ∈ I, v i = w i) : T.readings F E I u v = T.readings F E I u w := by
  ext x
  constructor
  · rintro ⟨fit,g,rfl⟩
    exact ⟨fit.agree w same,g,(D).agree u w v g I (fun i hi => (same i hi).symm)⟩
  rintro ⟨fit,g,rfl⟩
  exact ⟨fit.agree v (fun i hi => (same i hi).symm),g,(D).agree u v w g I same⟩

theorem readings_nonempty (I : Finset (Fin l)) (u v : F.Vertex) :
    (T.readings F E I u v).Nonempty ↔ T.Fits F u v I :=
  ⟨fun h => h.choose_spec.1,fun h => ⟨_,h,1,rfl⟩⟩

variable (m₀ : Marking (decorated F hn M) Γ Λ)

def Decodes : Prop :=
  ∀ (event : (∀ i, decorated F hn M i) → Prop) (v : Options (decorated F hn M)) I b a,
    W.read I (flags l Γ Λ I b a ((m₀.rules event).record v)) =
      T.readings F E I (upper F hn M b v) (upper F hn M a v)

def origin (y : ∀ i, decorated F hn M i) : F.Vertex :=
  fun i => F.unmark hn i (Catalogue.marks F (M i)) (y i)

def endAt (I : Finset (Fin l)) (y : ∀ i, decorated F hn M i)
    (a : ∀ i : I, decorated F hn M i.val) : F.Vertex :=
  fun i => if h : i ∈ I then F.unmark hn i (Catalogue.marks F (M i)) (a ⟨i,h⟩)
    else origin F hn M y i

def field (I : Finset (Fin l)) (y : ∀ i, decorated F hn M i)
    (a : ∀ i : I, decorated F hn M i.val) : Set (Value W) :=
  T.readings F E I (origin F hn M y) (endAt F hn M I y a)

theorem decodes_of_field (eq : ∀ I y a, W.read I (m₀.value I y a) = T.field F E hn M I y a) :
    T.Decodes F E hn M m₀ := by
  intro event v I b a
  let y := atPoint (decorated F hn M) b v
  let z : ∀ i : I, decorated F hn M i.val := fun i => v i.val (a i.val)
  change W.read I (m₀.value I y z) = _
  rw [eq,field]
  apply T.readings_agree
  intro i hi
  rw [endAt,dite_eq_left hi]
  rfl

def withFlags (encode : Finset (Fin l) → Set (Value W) → Λ) :
    Marking (decorated F hn M) Γ Λ :=
  { m₀ with value := fun I y a => encode I (T.field F E hn M I y a) }

theorem withFlags_decodes (encode : Finset (Fin l) → Set (Value W) → Λ)
    (ok : ∀ I U, W.read I (encode I U) = U) :
    T.Decodes F E hn M (T.withFlags F E hn M m₀ encode) :=
  T.decodes_of_field F E hn M _ (fun I _ _ => ok I _)

theorem installed_decodes (code : Question W ↪ ℕ) (ok : T.Decodes F E hn M m₀) :
    T.Decodes F E hn M (install code (T.ask F E hn M) m₀) :=
  fun event v I b a => ok event v I b a

end Sheets
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.readings_agree
#print axioms QAProbe.Native.Sheets.readings_nonempty
#print axioms QAProbe.Native.Sheets.decodes_of_field
#print axioms QAProbe.Native.Sheets.withFlags_decodes
#print axioms QAProbe.Native.Sheets.installed_decodes
