import MRField.Release.QAProbeLedgerGaps
import MRField.Release.QAProbeLedgerReadings
import MRField.Release.QAProbeLedgerClean

/-! The prime equality for an actual selected pair. The two
ambient gaps are the only inputs concerning global lifts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 13700
namespace QAProbe.Ledger.Direct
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
  {C₀ : Type} {c : Atom (Arch.number k) (p^(m+1)) → C₀}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event) {Λ : Type} {W : Plan p l Λ}

local notation "π" => Coeff.pi p t
open MRField.Sampling.Series.Window
open MRField.FinitePair
variable [Algebra k ℂ] (C : ConstituentsAt A p t) {q n B : ℕ} (w : C.I)
    (d : trials C.pieces l q n B w)
local notation "P" => C.pieces
local notation "H" => C.proj w
local notation "D₀" => modules (C.pieces) l q n w
local notation "T₀" => C.test w d
local notation "M₀" => Matched.standard H C.B.pos C.B.bound D₀ d

variable (view : d.View) (ht : t ≤ m)
local notation "c₀" => offset (C.pieces w) q d.c false
local notation "c₁" => offset (C.pieces w) q d.c true
local notation "S" => Lifts.shape (lifts C w d) view ht

variable {M : ℕ} (Y : F.Matrix M) (u v : Fin l → Fin M)


local notation "L" => lifts C w d
local notation "act" => actions F C w d view ht Y u v
local notation "G₀" => matrixGrid F view.z ht Y
local notation "J₀" => view.K.erase view.z
local notation "K₀" => insert view.z (view.K.erase view.z)
local notation "η" => atVertex G₀ u v false
local notation "χ" => QACorner.Grid.lc G₀ u v false
local notation "φ" => η K₀
local notation "hc" => χ K₀
local notation "dyn" => Nonempty.some (Matched.standard_dynamics H φ hc C.B.pos C.B.bound D₀ d)

local notation "W₀" => first_scale F C w d view ht Y u v
local notation "W₁" => second_scale F C w d view ht Y u v


variable {N : ℕ} {E : ByOption F}
    (Z : (lifts C w d).Pair (E := E) (Y := Y) (u := u) (v := v) (N := N) view ht)


open MRScout.Lattice
local notation "X₀" => Lifts.Pair.primal Z act
local notation "Y₀" => Lifts.Pair.dual Z act
local notation "o₀" => placeAt F E Y view.z (u view.z)
local notation "o₁" => placeAt F E Y view.z (v view.z)
local notation "places" => QACorner.Rows.retain F Y u v view.z J₀
local notation "tx" => Lifts.Pair.leftTests act W₀ o₀ o₁
local notation "ty" => Lifts.Pair.rightTests act W₁ o₀ o₁
local notation "height" => 1+(Finset.card J₀+1)
local notation "inv" => MRScout.Reflect.locally φ hc
local notation "b₀" => C.dualCost n w
local notation "prim" => Matched.primary H D₀ d

variable {bot top : ℕ}


open MRScout.Orient MRScout.Orientation
variable {hn : 1 < p^(m+1)} {menu : Catalogue K}
    (w₀ w₁ : F.Marked hn view.z (Catalogue.marks F menu))
    (sel₀ : Chosen w₀ p) (sel₁ : Chosen w₁ p)
    [Module.Finite (ZMod p) (view.plan (C.test w d)).V]
    [Module.Finite (ZMod p) (view.plan (C.test w d)).W]
local notation "p₀" => QACorner.point sel₀.point
local notation "p₁" => QACorner.point sel₁.point
local notation "D" => design F P d T₀ view
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v

include Z in
theorem primes (inc : menu.Includes (D).singles) (hi : i ≠ 0)
    (odd : 2 < p) (dep : Depth P d) (reserve : ReservedLayer A s q)
    (left : (H).l + (n+1) ≤ q) (right : (H).l + b₀ ≤ 2*q)
    (pay : b₀ + (n+1) + (B+1) ≤ q)
    (ok : NormalOptions F ht E)
    (dist : QACorner.Rows.Distinct F Y u v view.z J₀)
    (cl : QACorner.Rows.Colors F Y u v view.z J₀)
    (prec : l+q ≤ N) (norm : Normal F P d E N u₀ view.z)
    (extra : Away F P d T₀ view u₀ v₀)
    (low : F.unmark hn view.z (Catalogue.marks F menu) w₀ = (u₀) view.z)
    (high : F.unmark hn view.z (Catalogue.marks F menu) w₁ = (v₀) view.z)
    (pt₀ : o₀ = p₀) (pt₁ : o₁ = p₁)
    (gap : ∀ side, MRChecks.Windows.free
      (Change.excluded A (atVertex G₀ u v side K₀) (QACorner.Grid.lc G₀ u v side K₀)) bot top)
    (room : ∀ r ≤ 2*q, r+height ≤ top ∧ bot+r+2 ≤ #J₀) :
    (D).reading u₀ v₀ (incl h (Catalogue.point F menu w₁)) =
    (D).reading u₀ v₀ (incl h (Catalogue.point F menu w₀)) := by
  have ready := depth F C w d view ht Y u v reserve left right
  have fit := budgets C w d pay
  have arr := Ledger.layout F ht E Y u v view.z J₀ ready ok dist cl
  have first := room ((H).l+(n+1)) (left.trans (by omega))
  have second := room ((H).l+b₀) right
  exact Z.readings act W₀ W₁ w₀ w₁ sel₀ sel₁ inc hi
    ((Fact.out : Nat.Prime p).odd_of_ne_two (by omega)) dep
    (clean_reserve reserve.clean) ready ok dist cl fit.1 fit.2 prec norm
    (fun x _ => cups F C w d view ht Y u v Z x) extra low high pt₀ pt₁
    (left_gap F C w d view ht Y u v Z odd arr.first (gap false) first.1 first.2)
    (right_gap F C w d view ht Y u v Z odd arr.second (gap true) second.1 second.2)

end QAProbe.Ledger.Direct
#print axioms QAProbe.Ledger.Direct.primes
