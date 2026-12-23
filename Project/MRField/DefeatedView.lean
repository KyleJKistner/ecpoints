import MRField.PossibleTable
import MRField.MissingStep
import MRField.ProperWindow

/-! # Detecting one failed frame after a test has been fixed for each possible table -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 9400
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}


open Arrays MRChecks.Relabel MRChecks.Tags MeasureTheory
open MRChecks.Patterns MRChecks.Blocks
namespace Series.Window
variable {f : Character k → Finset ℕ} {d colors l cap : ℕ}
    (W : Window s c E f a b J ε p d colors l cap)
    (he : 0 < ε) (hn : 1 < n) (menu : ℕ → Fin W.count → Menu L n)
    {Γ Λ : Type} [Fintype Γ] [Fintype Λ]



variable (r : (W.series he hn menu).Program Γ Λ)
    (palette : Γ → Fin W.count → Fin colors) (q : Vertex (Fin W.count))


local notation "S" => description (L := Λ) palette
local notation "Z" => W.series he hn menu
local notation "e₀" => half_pos (half_pos he)

open MRChecks.Layout MRChecks.ReadStep MRChecks.Patch MRChecks.Scored MRChecks.Twin
variable {W he hn menu r palette q} (t : W.Blocked he hn menu r palette q)
    {R U V : Type} [CommRing R] [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]
    {π : R} {h₀ : ℕ} (D : FinitePair.Data π h₀ W.count colors Λ U V)
local notation "T₀" => Blocked.table t
local notation "col" => palette t.i
local notation "sch" => W.schedule
local notation "v₀" => Blocked.singleton t

open MRChecks.Indexing MRChecks.Directions FinitePair Finset
variable {H₀ : Type} [Mul H₀] (ρ : H₀ → Module.End R U) (σ : H₀ → Module.End R V)
    {e : ℕ} (build : ∀ a : Candidate ρ σ D e, a.Test p)
local notation "Req" => Candidate ρ σ D e

def Exposed (a : Req) (v : a.View) :=
  a.T = T₀ ∧ (col v.z) = a.c ∧ W.u + l + 4 ≤ v.K.card ∧
    (∃ y b : Fin W.count, normal v.split y b ∧ col v.z = col y ∧ col v.z = col b) ∧
    wins (v.plan (build a)) T₀

def Rejects (a : Req) (v : a.View) :=
  ∃ frame : Frame t.cut.aux q v.K,
    frame.z = v.z ∧ frame.o = v.o ∧
    ¬ Nonempty (MRChecks.Records.Step (t.θ : Measure (Records W.count Γ Λ)) (tests _ _) p
      ((S).B q) (t.cut.event q) (info (tests _ _) q v.K) (info (tests _ _) q ↑(insert frame.o v.K)))

theorem Blocked.defeated
    (bound : colors * D.left.grade.cap + colors * D.right.grade.cap ≤ cap)
    (valid : Initial.covers D.left v₀ ∧ Initial.covers D.right v₀)
    (live : ∃ y : V, y ∉ MRChecks.Power.multiples π (e+1) V)
    (cover : ∀ c B, (∃ j, j ∉ B) → Data.Covered ρ σ D T₀ c B) :
    ∃ (a : Req) (v : a.View), Exposed t D ρ σ build a v ∧ Rejects t D ρ σ a v := by
  obtain ⟨j,hj,w,_,_,z,y,b,triple,no⟩ := t.missing D bound valid
  have room : (sch).n j+2 < W.count := strict_room (colors := colors) (l := l) (b := W.u) hj
  have proper : ∃ i, i ∉ front w ((sch).n j+2) := by
    refine ⟨w.symm ⟨_,room⟩,?_⟩
    simp [front]
  let a : Req := ⟨T₀,col z,front w ((sch).n j+2),cover _ _ proper,live⟩
  by_contra none
  apply no (build a)
  intro d₁ hd split norm P₀ win
  obtain ⟨fr,hz,ho⟩ := frame_at t.cut.off w room.le hd triple.1
  let K := initial w ((sch).n j+d₁)
  have mem : z ∈ K := hz ▸ fr.hz
  have sub : ↑(insert fr.o K) ⊆ a.B := by
    intro i h
    change (w i).val < (sch).n j + 2
    rcases mem_insert.mp h with e'|inside
    · rw [e',ho]
      omega
    have hh : (w i).val < (sch).n j+d₁ := (mem_filter.mp inside).2
    omega
  let v : a.View := ⟨K,z,fr.o,mem,fr.ho,sub,split⟩
  have shown₀ : Exposed t D ρ σ build a v := by
    refine ⟨rfl,rfl,?_,⟨y,b,norm,triple.2.2.2.2.2.2.1,triple.2.2.2.2.2.2.2⟩,win⟩
    change W.u + l + 4 ≤ (initial w ((sch).n j+d₁)).card
    rw [MRChecks.Indexing.size w (by omega)]
    exact (W.enough j).trans (Nat.le_add_right _ _)
  refine ⟨fr,hz,ho,?_⟩
  by_contra miss
  exact none ⟨a,v,shown₀,fr,hz,rfl,miss⟩

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.Blocked.defeated
