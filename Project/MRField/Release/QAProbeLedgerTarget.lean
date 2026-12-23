import MRField.Release.QAProbeLedgerConcrete
import MRField.Release.QAProbeLedgerRegular
import MRField.Release.QAProbeLedgerFrame

/-! Every retained-site test of the old ledgers for the actual
ConstituentsAt package. The two frame returns are proved by §2 and
§6 for every point, including the lower local character. -/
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

theorem cups (x : QACorner.Point) : Z.CupsAt act W₀ W₁ x :=
  Model.model_cups H η hc (χ ∅) C.B.pos C.B.bound (Matched.primary H D₀ d)
    (L).left.q (Z.first.compatible (act).first)
    M₀ (Matched.at_char H φ hc C.B.pos C.B.bound D₀ d) dyn
    (L).right.q (Z.second.compatible (act).second) x

theorem retained (ok : ReservedLayer A s q)
    (left : (C.proj w).l + (n+1) ≤ q)
    (right : (C.proj w).l + C.dualCost n w ≤ 2*q)
    (apart : ∀ j, Function.Injective (F.prime ∘ Y j))
    (changes : ∀ j ∈ J₀, u j ≠ v j)
    (cl : QACorner.Rows.Colors F Y u v view.z J₀) :
    Z.Retained act :=
  Z.retained_of_cups act W₀ W₁ (depth F C w d view ht Y u v ok left right)
    apart changes cl (fun _ => cups F C w d view ht Y u v Z _)

end QAProbe.Ledger.Direct
#print axioms QAProbe.Ledger.Direct.cups
#print axioms QAProbe.Ledger.Direct.retained
