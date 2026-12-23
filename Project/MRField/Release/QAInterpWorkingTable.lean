import MRField.Release.QAInterpPushCut

/-! The proper-face polynomial in the chosen stable lattice. Its
detector uses only a first-level bound on this lattice. -/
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
  (j : Fin l) (ht : t ≤ m) (E : ByOption F) (Y : F.Matrix M)
  (u v : Fin l → Fin M) (J' : Finset (Fin l)) (side : Bool)
  {P : QADuality.Piece A p t} (L : Working P) (c₀ : L.space)
namespace Working
local notation "G₀" => matrixGrid F j ht Y
local notation "D" => insert j J'
local notation "π" => Coeff.pi p t
local notation "D₀" => patch (tameMarks k) F E Y
local notation "τ" => atMarks D₀ F Y
local notation "X" => L.values side G₀ u v

structure Table (n : ℕ) where
  active : ∀ S ⊂ insert j J', P.Active m side ((matrixGrid F j ht Y).χ (vertex u v S))
  cut : Cut (matrixGrid F j ht Y) u v side L.rep (L.values side G₀ u v) c₀ j J'
  marked : ∀ i a, cut.Marked i a (τ i a)
    (Submodule.Quotient.mk (X ∅ (τ i (u i))) : Dig π n (↥L.space))

variable (ref : F.Vertex) (reserve : exceptions A p ⊆ s.S)
    (bound : L.Size F j ht side d) (ok : NormalOptions F ht E)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))

include reserve bound ok apart in
theorem table_exists (out : j ∉ J') (prec : #D ≤ n)
    (active : ∀ S ⊂ D, P.Active m side ((G₀).χ (vertex u v S)))
    (mono : ∀ H ⊂ D, QAInterp.Mono π τ (L.list F j ht ref side d) u v H X n) :
    Nonempty (L.Table F j ht E Y u v J' side c₀ n) := by
  have rb := (contains_bad A p).trans reserve
  have quiet := panel_quiet A D₀ F rb
  have good (S : Finset (Fin l)) (hs : S ⊂ D) :=
    L.good side G₀ u v (fixedRegion F) (fixedTwist F j ht ref side) (awayTests D₀ F) τ
      S (active S hs) (local_everywhere F j ht ref side D₀ quiet Y apart u v S)
  obtain ⟨T⟩ := cut_exists G₀ u v side L.rep X c₀ j J' out L.regular
    (L.commonTests F j ht ref side) (awayTests D₀ F) τ (L.list F j ht ref side d)
    (L.patched_list F j ht ref side E Y reserve bound ok) prec mono good
  exact ⟨⟨active,T,mark_from_panel F j ht E Y u v J' side T rb ok apart L.embed
    (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun _ _ => rfl)
    (L.list F j ht ref side d) mono (fun S hs => (good S hs).2.2.2)⟩⟩

namespace Table
variable {F j ht E Y u v J' side L c₀}
    (T : L.Table F j ht E Y u v J' side c₀ n)

def ambient := T.cut.push L.space.subtype P.representation P.regular (fun _ _ => rfl)

theorem onTrace : T.ambient.OnTrace P.lattice.subtype := by
  refine ⟨Subtype.val_injective,fun _ _ => rfl,fun y q => (P.multiples_iff y q).mp,?_⟩
  intro S hs
  obtain ⟨o,hx,_,_⟩ := L.valid side _ (T.active S hs)
  exact hx.local_mem (fun _ : Unit => Set.univ) (fun _ => atVertex G₀ u v side S)
    (fun _ _ _ => rfl)

theorem primitive : ∃ g, T.cut.raw g ∅ ∉ multiples π 2 (↥L.space) := by
  have sub : (∅ : Finset (Fin l)) ⊂ D :=
    Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,(insert_ne_empty _ _).symm⟩
  obtain ⟨g,hg⟩ := L.shifted_primitive side G₀ u v ∅ (T.active ∅ sub) c₀
  have he := T.cut.read g ∅ sub
  simp only [eval,powerset_empty,sum_singleton,card_empty,pow_zero,one_smul] at he
  exact ⟨g,he.symm ▸ hg⟩

theorem continuous : T.cut.facets.continuous := by
  apply T.cut.continuous
  intro H hh q
  let x := shifted G₀ u v (actSign p t side) L.rep X c₀ H
  let places := fun _ : Unit => (Set.univ : Set (SAV.GK k))
  let ψ := fun _ : Unit => (atVertex G₀ u v side H : SAV.GK k → Indices p t)
  have hx : x ∈ L.tests places ψ := T.onTrace.vertex places ψ H hh (fun _ _ _ => rfl)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(L.tests_lc places ψ x hx q).eventually_eq g] with w hw
  exact (Submodule.Quotient.eq _).mpr ((L.digits.congr q (x w) (x g)).mp hw)

end Table
end Working
end QAInterp
#print axioms QAInterp.Working.table_exists
#print axioms QAInterp.Working.Table.onTrace
#print axioms QAInterp.Working.Table.primitive
#print axioms QAInterp.Working.Table.continuous
