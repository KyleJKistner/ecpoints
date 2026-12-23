import MRField.Release.QAProbeSlotMatrix
import MRField.Release.QAProbeSlotKnown
import MRField.Release.QAProbeWorkingLabel
import MRField.Release.QAProbeWorkingFixed

/-! Use the observed singletons and single faces of the actual
marked matrix to obtain every proper interpolation hypothesis and
every integral lift needed by its two old sheets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
namespace QAProbe.Slot
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Γ Λ : Type} (W : Plan p l Λ)

open Panel

open MRChecks.Relabel QAProbe.Native
open MRField.Arrays QAProbe.Record QAProbe.ReadingPlan
open MRChecks.Tags MRChecks.ReadStep MRChecks.Predicate MRChecks.Patterns MeasureTheory
open scoped MeasureTheory
variable {q : Vertex (Fin l)} {I : Finset (Fin l)}
    {θ : ProbabilityMeasure (Records l Γ Λ)}
    {A' : MRChecks.Tags.Action (tests _ _) (θ : Measure (Records l Γ Λ))}
    {E : MRChecks.Predicate.Family (Fin l) (Records l Γ Λ)}
    {R : Cut A' q E} (fr : Frame R.aux q I)
    (u : Vertex (Fin l))
    {S : Shape A m t W} (T : Sheets S) (F : r.Panel e.event) (E₀ : ByOption F)
    (hn : 1 < p^(m+1)) (M : Fin l → Catalogue K)
    (m₀ : Marking (decorated F hn M) Γ Λ)
    (event₀ : (∀ i, decorated F hn M i) → Prop)
    (draws : Options (decorated F hn M))

    (P : WorkingPair A p t) (ref seed : F.Vertex) (n d : ℕ)
    {q₀ : ℕ}

local notation "Y" => matrix fr u F hn M draws
local notation "cols" => columns W fr u F hn M draws
local notation "b₀" => lowerIndex W fr
local notation "b₁" => upperIndex W fr
local notation "ω" => Rules.record (Marking.rules m₀ event₀) draws
local notation "U₁" => insert fr.o W.J

def Contains : Prop :=
  ∀ H ⊆ insert fr.o W.J, ∀ label ∈ seen (flags l Γ Λ) R H, (W.read H label).Nonempty

def Paints (j : Fin l) (ht : t ≤ m) : Prop :=
  ∀ x : Options (decorated F hn M), ∀ y a,
    flags l Γ Λ ∅ y a ((m₀.rules event₀).record x) ∈ seen (flags l Γ Λ) R ∅ →
    SameColor P F j ht ref E₀ seed n d (upper F hn M y x)

variable (ok : Rules.record (Marking.rules m₀ event₀) draws ∈ known W fr u)
    (hz : S.z = fr.z) (ho : S.o = fr.o)
    (B : Finset (Fin l)) (subB : B ⊆ W.J)
    (colors : Paints (R := R) F E₀ hn M m₀ event₀ P ref seed n d S.z S.ht)

include ok
include subB colors in
theorem color_at (H : Finset (Fin l)) (hH : H ⊆ U₁) :
    SameColor P F S.z S.ht ref E₀ seed n d (F.corner Y (QAInterp.vertex b₀ (b₁ B) H)) := by
  rw [matrix_corner W fr u F hn M draws B H hH]
  exact colors draws _ _ (known_at W fr B H ok subB hH).2

omit ok [NumberField k] in
theorem held (S : Shape A m t W) (hz : S.z = fr.z) (B : Finset (Fin l)) :
    b₁ B S.z = b₀ S.z := by
  rw [hz]
  exact index_z W fr B (hz ▸ S.z_out)

include subB colors hz in
theorem old_stamp (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (depth : recordingDepth l q₀ ≤ n) :
    P.Punctured F S.z S.ht ref E₀ Y b₀ (b₁ B) W.J n d := by
  refine punctured (seed := seed) apart S.z_out depth ?_
  intro H hH
  have sub : H.erase S.z ⊆ U₁ := by
    intro i hi
    exact mem_insert_of_mem ((mem_insert.mp (hH.1 (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1)
  have e : QAInterp.vertex b₀ (b₁ B) H = QAInterp.vertex b₀ (b₁ B) (H.erase S.z) := by
    funext i
    by_cases he : i = S.z
    · subst i
      simp [QAInterp.vertex,held W fr S hz B]
    simp [QAInterp.vertex,he]
  rw [e]
  exact color_at W fr u F E₀ hn M m₀ event₀ draws P ref seed n d ok B subB colors _ sub

include subB hz ho in
theorem old_integral (reads : T.Decodes F E₀ hn M m₀) (bound : Contains W fr) :
    T.Integrable F Y b₀ (b₁ B) (insert S.o W.J) := by
  rw [ho]
  refine Sheets.fixed_integrable (held W fr S hz B) ?_
  intro H hH
  have good := bound H hH _ (known_at W fr B H ok subB hH).1
  rw [reads event₀ draws, T.readings_nonempty] at good
  rw [origin_eq W fr u F hn M draws]
  exact good.agree _ (fun i hi => (matrix_end W fr u F hn M draws B i (hH hi)).symm)

end QAProbe.Slot
#print axioms QAProbe.Slot.color_at
#print axioms QAProbe.Slot.held
#print axioms QAProbe.Slot.old_stamp
#print axioms QAProbe.Slot.old_integral
