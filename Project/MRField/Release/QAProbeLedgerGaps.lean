import MRField.Release.QAProbeLedgerTarget
import MRField.Release.QAProbeLedgerEffective
import MRField.Release.QAProbeLedgerRegion

/-! Apply the two actual ambient gaps at the installed test. The
return on the left is the index power and that on the right is the
power of the opposite quotient. -/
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

def left_gap (odd : 2 < p)
    (off : QACorner.Kummer.Outside A φ places o₀ o₁)
    (gap : MRChecks.Windows.free (Change.excluded A φ hc) bot top)
    (upper : (H).l+(n+1)+height ≤ top)
    (lower : bot+((H).l+(n+1))+2 ≤ #J₀) :
    (X₀).Window o₀ o₁ tx :=
  gapWindow (C.pieces w false) φ hc (prim).index.scale (prim).index.composite
    (W₀).carry (L).left.q (act).sx (Z.first.compatible (act).first)
    places o₀ o₁ odd (W₀).full off gap upper lower

def right_gap (odd : 2 < p)
    (off : QACorner.Kummer.Outside A φ⁻¹ places o₀ o₁)
    (gap : MRChecks.Windows.free (Change.excluded A φ⁻¹ inv) bot top)
    (upper : (H).l+b₀+height ≤ top)
    (lower : bot+((H).l+b₀)+2 ≤ #J₀) :
    (Y₀).Window o₀ o₁ ty :=
  gapWindow (C.pieces w true) φ⁻¹ inv (M₀).pass (Transfer.quotient_back (M₀).i (M₀).J b₀)
    (W₁).carry (L).right.q (act).sy (Z.second.compatible (act).second)
    places o₀ o₁ odd (W₁).full off gap upper lower

end QAProbe.Ledger.Direct
#print axioms QAProbe.Ledger.Direct.left_gap
#print axioms QAProbe.Ledger.Direct.right_gap
