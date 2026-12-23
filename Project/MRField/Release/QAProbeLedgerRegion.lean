import MRField.Release.QAProbeLedgerRegular
import MRField.Release.QAProbeLedgerBounds
import MRField.Release.QAProbeLedgerLayout
import MRField.Release.QACornerCover

/-! The §6 region for the actual shifted pair. Both normalized
tests and the off-site tests come from the carried registered
polynomials, on the same points chosen in the marked experiment. -/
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


open QACorner
local notation "o₀" => placeAt F E Y view.z (u view.z)
local notation "o₁" => placeAt F E Y view.z (v view.z)
local notation "α₀" => elementAt F E Y view.z (u view.z)
local notation "α₁" => elementAt F E Y view.z (v view.z)
local notation "places" => QACorner.Rows.retain F Y u v view.z J₀
local notation "e₀" => marked_map F E Y view.z (u view.z)
local notation "e₁" => marked_map F E Y view.z (v view.z)
local notation "φ" => η K₀
local notation "hc" => χ K₀

abbrev leftTests (o e' : QACorner.Point) :=
  Kummer.conditionsOn A φ hc places o e' L.map C₀.left.q

abbrev rightTests (o e' : QACorner.Point) :=
  Kummer.conditionsOn A φ⁻¹ (Reflect.locally φ hc) places o e' L'.map C₀.right.q

theorem region (ready : QACorner.Ready A s (1+max L.d L'.d))
    (ok : NormalOptions F ht E)
    (dist : QACorner.Rows.Distinct F Y u v view.z J₀)
    (cl : QACorner.Rows.Colors F Y u v view.z J₀)
    (px : C₀.left.Budget q) (py : C₀.right.Budget q) (prec : l+q ≤ N)
    (norm : Normal F P d E N u₀ view.z)
    (cp : ∀ j, Kummer.Keep places o₀ o₁ j → Z.CupsAt a₀ L L' j) :
    (Z.primal a₀).Region R.f (S).kill (Z.dual a₀) places o₀ o₁
      (leftTests a₀ L o₀ o₁) (rightTests a₀ L' o₀ o₁) := by
  have arranged := Ledger.layout F ht E Y u v view.z J₀ ready ok dist cl
  have hx := Z.first.tests L dist.apart prec px arranged.many norm.1 o₀ o₁ α₀ α₁ e₀ e₁
    arranged.anchor arranged.old_prime.good arranged.new_prime.good
    arranged.old_prime.inertia arranged.new_prime.inertia
  have hy := Z.second.tests L' dist.apart prec py arranged.many norm.2 o₀ o₁ α₀ α₁ e₀ e₁
    arranged.anchor.inverse arranged.old_prime.good arranged.new_prime.good
    arranged.old_prime.inertia arranged.new_prime.inertia
  exact QACorner.Sites.region A η hc (χ ∅) R.f (S).kill L.map L'.map
    L.carry L'.carry C₀.left.q C₀.right.q X₀ Y₀ L.full L'.full L.sep L'.sep
    (Z.first.profile L) (Z.second.profile L') places o₀ o₁ arranged cp
    (Z.first.off_test L) (Z.second.off_test L') hx.1 hy.1 hx.2 hy.2

end Lifts.Pair
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lifts.Pair.leftTests
#print axioms QAProbe.Ledger.Lifts.Pair.rightTests
#print axioms QAProbe.Ledger.Lifts.Pair.region
