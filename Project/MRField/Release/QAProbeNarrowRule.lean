import MRField.Release.QAProbeNarrow
import MRField.Release.QAProbeReceipt

/-! One trial in a family with a stronger sampled event. Widen only
for the arithmetic constructions. The oldRule below is a statement
about the original experiment and law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 6800
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase MRField.Arrays QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
open MRChecks.Layout MRChecks.Directions MRChecks.Tags MRChecks.Relabel
open Panel Record
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b ε : ℝ} {J : ℕ} {A : SAV.AbVar k}
  {E : Character k → Prop} {T : Series s c E a b J ε}
  {Γ Λ : Type} {W : Plan p l Λ}
  (D : T.Family l) (step : ∀ χ, E χ → atLayer A p t (m+1) χ)

structure Trial (W : Plan p l Λ) where
  z : Fin l
  o : Fin l
  sheet : ∀ d, Design ((D.panels d).widen step) W
  hz : ∀ d, (sheet d).z = z
  ho : ∀ d, (sheet d).o = o
  guard : ∀ d, (Fin 3 → (D.panels d).Vertex) → Prop

namespace Trial
variable {D step} (P : Trial D step W)
    (he : 0 < ε) (hn : 1 < p^(m+1)) (M : ℕ → Fin l → Catalogue K)
    (code : Question W ↪ ℕ) (r : (D.rich he hn (menus D M)).Program Γ Λ)
    (q anchor u : Vertex (Fin l))

abbrev queries := phaseTags W.J P.z P.o q anchor
abbrev gridTags := oldTags W.J P.z P.o q anchor u
abbrev batches (d : ℕ) := (P.sheet d).flexible.narrow (D.panels d) step

def ask (d : ℕ) : Question W → Record.Triple ((D.rich he hn (menus D M)).X d) → Prop :=
  (P.sheet d).poll hn (M d) (P.guard d)

theorem out : P.z ∉ W.J := by rw [← P.hz 0]; exact (P.sheet 0).z_out
theorem extra_out : P.o ∉ W.J := by rw [← P.ho 0]; exact (P.sheet 0).o_out
theorem diff : P.z ≠ P.o := by rw [← P.hz 0,← P.ho 0]; exact (P.sheet 0).diff

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]

def request (d : ℕ) := (P.sheet d).choices

def installed : Prop :=
  ∀ᶠ d in atTop, (M d P.z).Includes (P.request d) ∧
    Stores code (P.ask he hn M d) (r d)

theorem includes (d : ℕ) (inc : (M d P.z).Includes (P.request d)) :
    (M d P.z).Includes (P.batches d).catalogue ∧ (M d P.z).Includes (P.sheet d).singles :=
  ⟨fun c b h => inc c b ((P.sheet d).offers_old c b h),
    fun c b h => inc c b ((P.sheet d).offers_single c b h)⟩

def accepts (Ω : Set (Observation W)) : Set (Records l Γ Λ) :=
  {ω | ∃ V ∈ Ω, report code (P.gridTags q anchor u) ω = some V}

variable (hr : P.installed he hn M code r)
  (ha : ∀ j, q j ≠ anchor j) (hu : ∀ j, anchor j ≠ u j)
include hr ha hu

theorem rule {Y : Set (Records l Γ Λ)} {Ω : Set (Observation W)}
    (accept : Y ⊆ P.accepts code q anchor u Ω) :
    oldRule D he hn M r P.batches q u P.z (anchor P.z)
      (mask (P.queries q anchor)) (phase code (P.queries q anchor) 0) Y Ω := by
  filter_upwards [hr] with d hd
  obtain ⟨inc,stored⟩ := hd
  let L := P.sheet d
  let event := (D.rich he hn (menus D M)).event d
  refine ⟨(P.includes M d inc).1,L.refAt hn (M d) q anchor,?_,?_,?_⟩
  · rw [queries,← P.hz d,← P.ho d]
    exact fun v w h => L.ref_old hn (M d) q anchor (ha L.z) v w h
  · rw [queries,← P.hz d,← P.ho d]
    exact fun v => L.poll_zero hn (M d) _ code (r d) event stored q anchor v
  intro v hv
  obtain ⟨V,hV,heq⟩ := accept hv
  rw [gridTags,← P.hz d,← P.ho d] at heq
  have ev := L.receipt_read hn (M d) (P.guard d) code (r d) event stored v
    (oldTags W.J L.z L.o q anchor u)
  have h₁ := (L.receipt_iff hn (M d) _ _ V).mp (ev.symm.trans heq)
  let idx := L.number (L.columns hn (M d) q anchor u v) h₁.1.1
  refine ⟨idx,Batch.narrow_valid (D.panels d) step _ idx (L.valid_flexible idx),?_,?_⟩
  · have eq : (L.flexible.data idx).observed = V := (L.span_flexible idx).trans h₁.2
    exact eq.symm ▸ hV
  intro H hH g
  exact congrFun (L.swapped hn (M d) q anchor u v ha hu H (mem_powerset.mp hH)) (incl h g)

theorem displays (Ω : Set (Observation W)) :
    D.Displays he hn (menus D M) r (power (p^(m+1)) (Archive.bound W (Archive.precision W)))
      (cost (p^(m+1)) (Archive.bound W (Archive.precision W)) 3 s.S.card a)
      q u P.z (mask (P.queries q anchor)) (phase code (P.queries q anchor) 0)
      (P.accepts code q anchor u Ω) W Ω :=
  displayOld D he hn M r (fresh_mem _ _ _ _ _)
    (mem_erase.mpr ⟨fun e => ha _ (congrArg Prod.snd e.symm),anchor_mem _ _ _ _ _⟩)
    P.out (P.rule he hn M code r q anchor u hr ha hu (Set.Subset.refl _))

end Trial
end QAProbe.Native
#print axioms QAProbe.Native.Trial.out
#print axioms QAProbe.Native.Trial.extra_out
#print axioms QAProbe.Native.Trial.diff
#print axioms QAProbe.Native.Trial.includes
#print axioms QAProbe.Native.Trial.rule
#print axioms QAProbe.Native.Trial.displays
