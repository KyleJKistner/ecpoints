import MRField.Release.QAProbeLocal

/-! One marked Frobenius for every cochain sheet in a finite catalogue. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QAProbe
open MRField MRField.Sampling MRField.Sampling.Experiment.Axes.Panel
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Sites MRField.Euler
open MRField.Primes.Cells MRField.Symbols Local Finset IntermediateField
open MRChecks.Layout MRChecks.Cochains
open scoped Classical

variable {k : Type} [Field k] [NumberField k]
  {L K : IntermediateField ℚ ℂ} [NumberField L] [NumberField K] {h : Arch.number k ≤ L}
  {n p : ℕ} [Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {a b U ε : ℝ} {x i J l t B : ℕ} {E : Character k → Prop}
  {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
  {P : e.Vector → Prop} (F : r.Panel P)
  {Λ : Type} {W : Plan p l Λ}

open MRField.Phase MRChecks.Fresh MRField.Frobenius

structure Catalogue (L : IntermediateField ℚ ℂ) where
  Z : Type
  [finite : Fintype Z]
  item : Z → Entry L
  budget : Z → ℕ

attribute [instance] Catalogue.finite

namespace Catalogue
variable (C : Catalogue L)

def marks := menu F C.item C.budget

theorem onto : Function.Surjective (marks F C).q :=
  MonoidHom.rangeRestrict_surjective (MonoidHom.pi (fun j => imageMap F (C.item j)))

def contains (d : Entry L) (B : ℕ) := ∃ j, C.item j = d ∧ C.budget j = B

/-- Listing a finite family does not require a bound on the number of histories. -/
def list {Z : Type} [Fintype Z] (d : Z → Entry L) (b : Z → ℕ) : Catalogue L :=
  ⟨Z,d,b⟩

omit [NumberField L] in
theorem listed {Z : Type} [Fintype Z] (d : Z → Entry L) (b : Z → ℕ) (j : Z) :
    (list d b).contains (d j) (b j) := ⟨j,rfl,rfl⟩

theorem small {d : Entry L} (hc : C.contains d B) (z : Fin l) (v : Fin t → F.Vertex)
    (hi : i ≠ 0) (hb : Nat.card d.Y ≤ B) (hl : IsLocallyConstant d.f)
    (hu : Quiet d.f (support F v)) :
    ∃ Q : Probe F (marks F C) (power n B) (cost n B t s.S.card a),
      Q.R = support F v ∧ ∀ g g' : GK L, Q.proj ((marks F C).q g) = Q.proj ((marks F C).q g') →
        d.f g = d.f g' := by
  obtain ⟨j,rfl,rfl⟩ := hc
  refine ⟨probe F C.item C.budget j z v hi hb hl hu,rfl,fun g g' he => ?_⟩
  exact congrArg (fun y : ((outgoingMap F).prod (C.item j).f).range => y.val.2) he

variable {hn : 1 < n} {z : Fin l}

/-- Conjugate by the mark's common group lift, before applying the powering unit. -/
def frob (y : F.Marked hn z (marks F C)) : GK L :=
  let u := (onto F C y.val.2.2.1).choose
  u⁻¹ * globalFrob ((F.shield z).avoid _ (mem_segment.mp y.val.1.prop).2.2) y.val.2.1 * u

def point (y : F.Marked hn z (marks F C)) : GK L :=
  frob F C y ^ y.val.2.2.2.val.val

theorem point_eq (y : F.Marked hn z (marks F C)) :
    (marks F C).q (point F C y) = traceOf (marks F C).q (F.shield z).avoid y.val := by
  unfold point frob traceOf CyclicTests.rotate Frobenius.read
  dsimp only
  rw [map_pow,map_mul,map_mul,map_inv,(onto F C y.val.2.2.1).choose_spec]

theorem read_point {m : ℕ} {R : ℝ} (Q : Probe F (marks F C) m R)
    (y : F.Marked hn z (marks F C)) :
    (Q.proj.comp (marks F C).q) (point F C y) = (Q.read y).val := by
  rw [MonoidHom.comp_apply,point_eq]
  rfl

end Catalogue

open Catalogue
namespace Archive

variable (T : Archive W (GK (Arch.number k)))

def observed : Observation W := Submodule.span (ZMod p) (Set.range T.coeff)

/-- Raw old cochain hypotheses. No quotient, factorization or reading is supplied. -/
structure ReadyAt (C : Catalogue L) (B t : ℕ) : Prop where
  bounded : T.Bounded B
  listed : C.contains (T.entry h bounded) (bound W B)
  continuous : T.ContinuousSheets
  inertia : ∀ a j, optionInertia F (T.τ a j)
  old_places : ∃ v : Fin t → F.Vertex, T.Unramified (allowed F v)

variable {C : Catalogue L} {hn : 1 < n} {z : Fin l}

def evaluateAt (y : F.Marked hn z (marks F C)) (H : Finset (Fin l)) : ZMod p :=
  value (T.sheets (bits W.s.pads H) (bits W.s.cells H)) (incl h (point F C y))

/-- The same quotient can evaluate every unshifted secondary cochain on
the whole group, including elements outside the sampled fibre. -/
structure Carried (C : Catalogue L) (B t : ℕ) where
  Q : Probe F (marks F C) (power n (bound W B)) (cost n (bound W B) t s.S.card a)
  vertices : Fin t → F.Vertex
  primes : Q.R = support F vertices
  raw : Boxes W → Q.D → ZMod p
  desc : ∀ d g, raw d (Q.proj ((marks F C).q g)) =
    (T.sheet d).proj ((T.sheet d).b (incl h g))

theorem carry_using (z : Fin l) (hi : i ≠ 0) (ht : T.ReadyAt F C B t)
    (v : Fin t → F.Vertex) (hu : T.Unramified (allowed F v)) :
    ∃ A : T.Carried F C B t, A.vertices = v := by
  obtain ⟨Q,hq,he⟩ := C.small F ht.listed z v hi (T.entry_order h ht.bounded)
    (T.entry_lc h ht.bounded ht.continuous)
    (T.entry_quiet h ht.bounded (fun _ hw => under F v hw) hu)
  let lift := fun d : Q.D => (Q.onto d).choose
  refine ⟨⟨Q,v,hq,fun d y =>
    T.decode (T.rep (incl h (lift y))) d.1 d.2 + (T.sheet d).offset,?_⟩,rfl⟩
  intro d g
  have eq : T.rep (incl h (lift (Q.proj ((marks F C).q g)))) = T.rep (incl h g) :=
    he _ _ (Q.onto _).choose_spec
  rw [eq,decode_rep,MRChecks.Fresh.value,sheet,sub_add_cancel]

theorem carry (z : Fin l) (hi : i ≠ 0) (ht : T.ReadyAt F C B t) :
    Nonempty (T.Carried F C B t) := by
  obtain ⟨v,hu⟩ := ht.old_places
  exact ⟨(T.carry_using F z hi ht v hu).choose⟩

theorem readings (hn : 1 < n) (z : Fin l) (hi : i ≠ 0) (ht : T.ReadyAt F C B t) :
    ∃ (Q : Probe F (marks F C) (power n (bound W B)) (cost n (bound W B) t s.S.card a))
      (O : OldReadings W (incl h) (Q.proj.comp (marks F C).q)
        Q.restriction (F.outgoing z)),
      O.span = T.observed ∧
      ∀ (y : F.Marked hn z (marks F C)) H, O.corners (Q.read y) H = T.evaluateAt F y H := by
  obtain ⟨A⟩ := T.carry F z hi ht
  let Q := A.Q
  let read := fun (d : Q.Fibre z) (a : Rows W) (c : Cols W) =>
    A.raw (a,c) d.val - (T.sheets a c).offset
  have agrees (d : Q.Fibre z) (g : GK L) (hg : (Q.proj.comp (marks F C).q) g = d.val)
      (a : Rows W) (c : Cols W) :
      read d a c = value (T.sheets a c) (incl h g) :=
    congrArg (fun x => x - (T.sheets a c).offset)
      ((congrArg (A.raw (a,c)) hg.symm).trans (A.desc (a,c) g))
  refine ⟨Q,⟨T.coeff,T.τ,T.sheets,T.old,fun a j => stops F (ht.inertia a j),read,agrees⟩,
    rfl,fun y H => ?_⟩
  exact agrees _ _ (read_point F C Q y) _ _

end Archive
end QAProbe
#print axioms QAProbe.Catalogue.point_eq
#print axioms QAProbe.Catalogue.small
#print axioms QAProbe.Archive.carry
#print axioms QAProbe.Archive.readings
