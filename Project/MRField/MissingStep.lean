import MRField.BlockedStage

/-! # A counterexample singles out a plateau, then defeats every fixed residual pairing -/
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
abbrev Blocked.table := seen (S).flag t.cut
abbrev Blocked.singleton := (r t.a₀).value ∅ t.z (fun j => t.z j.val)

local notation "T₀" => Blocked.table t
local notation "col" => palette t.i
local notation "sch" => W.schedule
local notation "v₀" => Blocked.singleton t

def Advances (w : MRChecks.Blocks.Order W.count) (j : ℕ) (z y b : Fin W.count)
    (G : D.Test T₀ (col z) (front w ((sch).n j+2)) p) :=
  ∀ d ≤ 1, ∀ v : MRChecks.Directions.Split ((MRChecks.Indexing.initial w ((sch).n j+d)).erase z),
    MRChecks.Indexing.normal v y b →
    let P := G.plan v
    wins P T₀ →
    ∃ frame : Frame t.cut.aux q (MRChecks.Indexing.initial w ((sch).n j+d)),
      frame.z = z ∧ (w frame.o).val = (sch).n j+d ∧
        Nonempty (MRChecks.Records.Step (t.θ : Measure (Records W.count Γ Λ)) (tests _ _) p
          ((S).B q) (t.cut.event q) (info (tests _ _) q (MRChecks.Indexing.initial w ((sch).n j+d)))
          (info (tests _ _) q ↑(insert frame.o (MRChecks.Indexing.initial w ((sch).n j+d)))))

theorem Blocked.missing
    (bound : colors * D.left.grade.cap + colors * D.right.grade.cap ≤ cap)
    (valid : Initial.covers D.left v₀ ∧ Initial.covers D.right v₀) :
    ∃ j < W.M, ∃ w : MRChecks.Blocks.Order W.count,
    score D.left T₀ (first w ((sch).n j)) = score D.left T₀ (front w ((sch).n j+2)) ∧
    score D.right T₀ (second w ((sch).n j)) = score D.right T₀ (front w ((sch).n j+2)) ∧
    ∃ z y b, Triple col w ((sch).n j) z y b ∧
    ∀ G : D.Test T₀ (col z) (front w ((sch).n j+2)) p, ¬ Advances t D w j z y b G := by
  by_contra none
  have lp := Initial.one D.left _ t.seen₀ valid.1
  have rp := Initial.one D.right _ t.seen₀ valid.2
  apply t.fails
  refine ⟨⟨col,score D.left T₀,score D.right T₀,
    MRChecks.Scored.growing _ _ lp,MRChecks.Scored.growing _ _ rp,
    fun I => (Nat.add_le_add (MRChecks.Scored.maximum _ _ I) (MRChecks.Scored.maximum _ _ I)).trans bound,?_⟩⟩
  intro j hj w left right z y b triple
  have good : ∃ G, Advances t D w j z y b G := by
    by_contra fail
    exact none ⟨j,hj,w,left,right,z,y,b,triple,fun G hg => fail ⟨G,hg⟩⟩
  obtain ⟨G,face⟩ := good
  obtain ⟨hl,hr⟩ := included w ((sch).n j)
  refine ⟨G.common ((sch).n j),G.generates lp rp _ hl hr left right,?_⟩
  intro d₀ hd detect
  have fit := (sch).fits j hj
  have ok : (sch).n j+d₀ ≤ W.count :=
    (Nat.add_le_add (le_refl _) (hd.trans (by decide : 1 ≤ 2))).trans fit
  obtain ⟨v,hv,det⟩ := G.build triple ok detect
  obtain ⟨frame,_,ho,data⟩ := face d₀ hd v hv det
  have success := MRChecks.Records.experiment (t.θ : Measure (Records W.count Γ Λ)) (tests _ _)
    p _ _ _ _ generated data.some
  rw [MRChecks.ArrayData.add w ho,MRChecks.ArrayData.sets] at success
  exact success

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.Blocked.missing
