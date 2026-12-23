import MRField.Release.QAInterpWorkingBox

/-! Trim each vertex independently. Extra may retain a maximizing
representative, a common gap, and any further characterwise conditions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F)
  {I : Type} (B : I → WorkingPair A p t) (extra : I → Character k → Prop)
namespace WorkingPair

def Present (m d : ℕ) (χ : Character k) := ∃ i, (B i).Usable m d χ ∧ extra i χ

def label (m d : ℕ) (χ : Character k) : Option I :=
  if h : Present B extra m d χ then some (Classical.choose h) else none

theorem label_some {χ : Character k} (h : Present B extra m d χ) :
    ∃ i, label B extra m d χ = some i :=
  ⟨_,dite_eq_left h⟩

theorem label_spec {χ : Character k} {i : I} (h : label B extra m d χ = some i) :
    (B i).Usable m d χ ∧ extra i χ := by
  unfold label at h
  split at h
  · rename_i good
    cases Option.some.inj h
    exact Classical.choose_spec good
  contradiction

def recordColor (n d : ℕ) (z : F.Vertex) : Option I × Paired A p t n l (l+d) :=
  let q := label B extra m d (F.χ z)
  (q,match q with
      | some i => (B i).paint F j ht ref E n d z
      | none => 0)

local notation "c₀" => recordColor F j ht ref E B extra n d

theorem recover {u v : F.Vertex} {i : I}
    (h : label B extra m d (F.χ v) = some i)
    (eq : F.record c₀ u = F.record c₀ v) :
    label B extra m d (F.χ u) = some i ∧
    F.record ((B i).paint F j ht ref E n d) u =
      F.record ((B i).paint F j ht ref E n d) v := by
  have h₀ := congrArg Prod.snd eq
  have hu : label B extra m d (F.χ u) = some i := (congrArg Prod.fst h₀).trans h
  have ec := congrArg Prod.fst eq
  refine ⟨hu,Prod.ext ec ?_⟩
  have h₁ := congrArg Prod.snd h₀
  simpa only [recordColor,Experiment.Axes.Panel.record,hu,h] using h₁

variable (Y : F.Matrix M) (u v : Fin l → Fin M) (J' : Finset (Fin l))
local notation "D" => insert j J'
local notation "z₀" => F.corner Y (vertex u v ∅)
local notation "z" => fun S => F.corner Y (vertex u v S)

theorem puncture (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (out : j ∉ J') (prec : #D ≤ n) (base : Present B extra m d (F.χ z₀))
    (eq : ∀ S ⊂ D, F.record c₀ (z S) = F.record c₀ z₀) :
    ∃ i, (B i).Punctured F j ht ref E Y u v J' n d ∧
      ∀ S ⊂ D, label B extra m d (F.χ (z S)) = some i ∧ extra i (F.χ (z S)) := by
  obtain ⟨i,hi⟩ := label_some B extra base
  have h (S) (hs : S ⊂ D) := recover F j ht ref E B extra hi (eq S hs)
  refine ⟨i,⟨apart,out,prec,(label_spec B extra hi).1.2,?_,fun S hs => (h S hs).2⟩,?_⟩
  · exact fun S hs => (label_spec B extra (h S hs).1).1.1
  exact fun S hs => ⟨(h S hs).1,(label_spec B extra (h S hs).1).2⟩

theorem whole [NeZero M] (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (base : Present B extra m d (F.χ (F.corner Y (fun _ => 0))))
    (eq : ∀ u v, F.record c₀ (F.corner Y u) = F.record c₀ (F.corner Y v)) :
    ∃ i, (B i).Box F j ht ref E Y n d ∧
      ∀ w, label B extra m d (F.χ (F.corner Y w)) = some i ∧ extra i (F.χ (F.corner Y w)) := by
  obtain ⟨i,hi⟩ := label_some B extra base
  have h (w) := recover F j ht ref E B extra hi (eq w (fun _ => 0))
  refine ⟨i,⟨apart,fun w => (label_spec B extra (h w).1).1,?_⟩,?_⟩
  · exact fun u v => (h u).2.trans (h v).2.symm
  exact fun w => ⟨(h w).1,(label_spec B extra (h w).1).2⟩

end WorkingPair
end QAInterp
#print axioms QAInterp.WorkingPair.label_spec
#print axioms QAInterp.WorkingPair.recover
#print axioms QAInterp.WorkingPair.puncture
#print axioms QAInterp.WorkingPair.whole
