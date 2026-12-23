import MRField.Release.QAProbeLedgerSource
import MRField.Release.QAProbeInverseEnds

/-! The simultaneous switch for the two scaled cuts, in the order
used by the register. Reversing the marks gives the positive switch
on the first column. The original marks still witness the shifts. -/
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

variable (cols : Fin 3 → F.Vertex) (b₀ : Boxes (view.plan T))
    (anchor : F.corner Y u = cols 0)
    (same : ∀ j ∈ (view.plan T).J, F.corner Y v j = Panel.alternative F (view.plan T) cols b₀ j)
    (ok : NormalOptions F ht E) (sep : Apart F (view.plan T) cols)
    (hs : badPlaces A p ⊆ s.S)

local notation "τ" => Design.mark (Design.withMarks (design F P d T view) (backwards E)) cols
local notation "φ" => Arch.group k

include anchor same ok sep

theorem signed (a : Rows W₀) (i j : Fin l) (hj : j ∈ (W₀).J) :
    Z.first.Z.digit (QACorner.residue p t) ((φ).symm (τ a i)) j =
      if j = i then ((W₀).s.matchAt a b₀.1 i : ZMod p) else 0 := by
  have eq : face F (cols 0) v₀ {j} = face F (cols 0) (Panel.alternative F W₀ cols b₀) {j} := by
    funext k
    by_cases he : k = j
    · subst k
      simp [face,same j hj]
    simp [face,he]
  have sl : slopeAt F view.z ht false (cols 0) v₀ (τ a i) j =
      slopeAt F view.z ht false (cols 0) (Panel.alternative F W₀ cols b₀) (τ a i) j := by
    rw [slopeAt,slopeAt,ratio,ratio,eq]
  have act : slopeAt F view.z ht false (cols 0) (Panel.alternative F W₀ cols b₀) (τ a i) j =
      if j = i then ((W₀).s.matchAt a b₀.1 i : Coeff.O p t) else 0 :=
    false_slope D E cols S ok sep b₀ a i j
  rw [Facets.digit,Z.first.slope,MulEquiv.apply_symm_apply,anchor,sl,act]
  split <;> simp

include hs in
theorem left (a : Rows W₀) :
    (Z.first.oldSide a₀.sx a₀.first (S).kill).Switches (τ a) ((W₀).s.matchAt a b₀.1) :=
  LevelSide.switches (S).kill (Z.primal a₀) _ (Z.ontoX a₀) _ _
    (fun i => Z.first.inert_base a₀.sx a₀.first (inverse_quiet D E cols hs a i))
    (Z.signed cols b₀ anchor same ok sep a)

include hs in
theorem right (a : Rows W₀) :
    (Z.second.oldSide a₀.sy a₀.second (Residue.dual_exponent R.f (S).kill)).Switches (τ a)
      (-(W₀).s.matchAt a b₀.1) := by
  refine LevelSide.switches (Residue.dual_exponent R.f (S).kill) (Z.dual a₀) _ (Z.ontoY a₀) _ _
    (fun i => Z.second.inert_base a₀.sy a₀.second (inverse_quiet D E cols hs a i)) ?_
  intro i j hj
  rw [Z.opposite,Z.signed cols b₀ anchor same ok sep a i j hj]
  split <;> simp

include Z in
omit same ok sep in
theorem ends (Q : (D).BoxAt u₀ v₀)
    (depth : Depth P d) (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (prec : l+q ≤ N)
    (listed : ∀ b i, ∃ w, cols b i = Y i w)
    (norm : ∀ i, endsAt (W₀).s.l i ∨ endsAt (W₀).s.r i → Normal F P d E N (cols 0) i)
    (a : Rows W₀) (i : Fin l) (hi : endsAt (W₀).s.l i ∨ endsAt (W₀).s.r i)
    (H : Finset (Fin l)) (hh : H ⊆ (W₀).J) : (D).val u₀ v₀ (τ a i) H = 0 := by
  refine Design.inverse_ends D E cols Y u₀ v₀ Q listed ?_ a i hi H hh
  intro j hj b J hJ
  have sel : Normal F P d E N u₀ j := anchor.symm ▸ norm j hj
  exact Z.normalized depth apart prec j sel b J hJ

end Lifts.Pair
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lifts.Pair.signed
#print axioms QAProbe.Ledger.Lifts.Pair.left
#print axioms QAProbe.Ledger.Lifts.Pair.right
#print axioms QAProbe.Ledger.Lifts.Pair.ends
