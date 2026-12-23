import MRField.Release.QACornerGenerator
import MRField.Release.QACornerSplitting
import MRField.Release.QACornerRetain

/-! # A moving chart from the two options in one direction -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
namespace QACorner.Rows
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (Y : F.Matrix M) (u v : Fin l → Fin M)
  (z : Fin l) (I : Finset (Fin l)) (ht : t ≤ m)
local notation "D" => insert z I
local notation "B" => matrixGrid F z ht Y
local notation "η" => atVertex B u v false
local notation "G" => SAV.GK k
local notation "K₀" => Arch.number k
local notation "R" => row F Y u v
local notation "S" => retain F Y u v z I

structure Distinct : Prop where
  apart : ∀ a, Function.Injective (F.prime ∘ Y a)
  change : ∀ a ∈ insert z I, u a ≠ v a

variable {F Y u v z I} {n : ℕ} (ready : Ready A s n) (d : Distinct F Y u v z I)

include d in
theorem Distinct.options (a : Fin l) (ha : a ∈ D) :
    F.prime (R ∅ a) ≠ F.prime (R D a) := by
  intro h
  have eq : vertex u v ∅ a = vertex u v D a := d.apart a h
  exact d.change a ha (by simpa [QAInterp.vertex,ha] using eq)

include ready in
theorem at_option (a : Fin l) (W T : Finset (Fin l)) (q : Point)
    (place : Point.place k q = F.prime (R W a))
    (ne : F.prime (R W a) ≠ F.prime (R T a)) :
    ∃ g, Kummer.Active (r := q.1) A q.2 n (η W) (η T) g := by
  obtain ⟨g,hg,order⟩ := generator_at F Y u v z ht W a q place
  exact ⟨g,option_good F ready _ q place,hg,order,option_split F ready _ q place,
    inactive F Y u v z ht W T a q place ne⟩

include ready d in
theorem both_options (o e' : Point)
    (old : Point.place k o = F.prime (R ∅ z)) (new : Point.place k e' = F.prime (R D z)) :
    ∃ g₀ g₁, Kummer.Active (r := o.1) A o.2 n (η ∅) (η D) g₀ ∧
      Kummer.Active (r := e'.1) A e'.2 n (η D) (η ∅) g₁ := by
  have ne := d.options z (mem_insert_self _ _)
  obtain ⟨g₀,h₀⟩ := at_option (z := z) (F := F) (Y := Y) (u := u) (v := v) ht ready z ∅ D o old ne
  obtain ⟨g₁,h₁⟩ := at_option (z := z) (F := F) (Y := Y) (u := u) (v := v) ht ready z D ∅ e' new ne.symm
  exact ⟨g₀,g₁,h₀,h₁⟩

end QACorner.Rows
#print axioms QACorner.Rows.Distinct.options
#print axioms QACorner.Rows.at_option
#print axioms QACorner.Rows.both_options
