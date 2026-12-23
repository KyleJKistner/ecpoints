import MRField.Release.QAProbeLedgerSource
import MRField.Release.QAProbeLedgerClassify
import MRField.Release.QAProbeLedgerLocal
import MRField.Release.QAProbeRetained

/-! Local cup conditions on the actual old sites imply the retained
clause of Source. Each pair uses the top twist of its own box. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 11000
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

open MRScout MRScout.Tower MRScout.Scalar MRField.Orbit
open MRScout.Reduction QACorner Inflation


namespace Lifts.Pair
variable {P d T F} {C₀ : Lifts P d T} {view : d.View} {ht : t ≤ m}
    {M N : ℕ} {E : ByOption F} {Y : F.Matrix M} {u v : Fin l → Fin M}
    {R : (C₀.shape view ht).Form}
    (Z : C₀.Pair (E := E) (Y := Y) (u := u) (v := v) (N := N) view ht)
    (a₀ : (C₀.shape view ht).Actions R F Y u v)

local notation "W₀" => view.plan T
local notation "D" => design F P d T view
local notation "S" => C₀.shape view ht
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "G₀" => GK (Arch.number k)


local notation "J₀" => view.K.erase view.z
local notation "K₀" => insert view.z (view.K.erase view.z)
local notation "grid₀" => matrixGrid F view.z ht Y
local notation "η" => atVertex grid₀ u v false
local notation "χ" => QACorner.Grid.lc grid₀ u v false
local notation "X₀" => Z.primal a₀
local notation "Y₀" => Z.dual a₀
local notation "sites₀" => Design.sites D u₀ v₀
variable (L : C₀.left.ScaleAt (atVertex (matrixGrid F view.z ht Y) u v false
      (insert view.z (view.K.erase view.z)))
      (QACorner.Grid.lc (matrixGrid F view.z ht Y) u v false
        (insert view.z (view.K.erase view.z))) a₀.ρ)
    (L' : C₀.right.ScaleAt (atVertex (matrixGrid F view.z ht Y) u v true
      (insert view.z (view.K.erase view.z)))
      (QACorner.Grid.lc (matrixGrid F view.z ht Y) u v true
        (insert view.z (view.K.erase view.z))) a₀.σ)

abbrev CupsAt (j : QACorner.Point) : Prop :=
  QACorner.Sites.Cups A η (χ K₀) (χ ∅) R.f (S).kill L.map L'.map
    C₀.left.q C₀.right.q X₀ Y₀ j

theorem many_of_colors (cl : QACorner.Rows.Colors F Y u v view.z J₀) :
    (J₀).Nonempty := by
  by_contra no
  have em := Finset.not_nonempty_iff_eq_empty.mp no
  have hi := cl.size
  simp [em] at hi

theorem retained_of_cups (ready : QACorner.Ready A s (1+max L.d L'.d))
    (apart : ∀ j, Function.Injective (F.prime ∘ Y j))
    (changes : ∀ j ∈ J₀, u j ≠ v j)
    (cl : QACorner.Rows.Colors F Y u v view.z J₀)
    (cups : ∀ w : ↥sites₀, Z.CupsAt a₀ L L' (QACorner.standard w.val)) :
    Z.Retained a₀ :=
  Ledger.retained A η (χ K₀) (χ ∅) R.f (S).kill L.map L'.map L.carry L'.carry
    C₀.left.q C₀.right.q X₀ Y₀ L.full L'.full L.sep L'.sep
    (Z.first.profile L) (Z.second.profile L') sites₀ (many_of_colors cl)
    ((D).classify Y u v ht ready apart changes cl) cups

end Lifts.Pair
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lifts.Pair.CupsAt
#print axioms QAProbe.Ledger.Lifts.Pair.many_of_colors
#print axioms QAProbe.Ledger.Lifts.Pair.retained_of_cups
