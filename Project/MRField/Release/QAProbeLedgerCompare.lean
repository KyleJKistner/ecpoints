import MRField.Release.QAProbeLedgerSource
import MRField.Release.QAProbeSeparate

/-! Compare scalar readings of the installed ledger on two actual
marked options. The region may have both test places added, while the
unchanged primitive keeps exactly the smaller set of old sites. -/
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


open MRScout.Orient MRScout.Orientation
theorem rotation :
    Z.first.Z.Switch (p^(m+1)) (F.χ (Panel.face F u₀ v₀ {view.z}) / F.χ u₀) := by
  refine (congrArg (fun x => Z.first.Z.Switch (p^(m+1)) (F.χ x / F.χ u₀))
    (grid_face F Y u v {view.z})).mpr ?_
  exact Z.first.realization.rotation ht

variable {hn : 1 < p^(m+1)} {menu : Catalogue K}
    (w₀ w₁ : F.Marked hn view.z (Catalogue.marks F menu))
    (sel₀ : Chosen w₀ p) (sel₁ : Chosen w₁ p)
    (px : QACorner.Point.Conditions k (Coeff.O p t) C₀.left.toLat.space)
    (py : QACorner.Point.Conditions k (Coeff.O p t) C₀.right.toLat.space)
    (places : Set (Site k))
local notation "o₀" => QACorner.point sel₀.point
local notation "o₁" => QACorner.point sel₁.point

variable [Module.Finite (ZMod p) (view.plan T).V] [Module.Finite (ZMod p) (view.plan T).W]

theorem compare_on (inc : menu.Includes (D).singles) (hi : i ≠ 0)
    (odd : Odd p) (depth : Depth P d)
    (apart : ∀ j, Function.Injective (F.prime ∘ Y j))
    (prec : l+q ≤ N) (hs : badPlaces A p ⊆ s.S) (ok : NormalOptions F ht E)
    (norm : Normal F P d E N u₀ view.z) (extra : Away F P d T view u₀ v₀)
    (low : F.unmark hn view.z (Catalogue.marks F menu) w₀ = (u₀) view.z)
    (high : F.unmark hn view.z (Catalogue.marks F menu) w₁ = (v₀) view.z)
    (diff : u view.z ≠ v view.z)
    (reg : (Z.primal a₀).Region R.f (S).kill (Z.dual a₀) places o₀ o₁ px py)
    (sub : (D).sites u₀ v₀ ⊆ places)
    (wx : (Z.primal a₀).Window o₀ o₁ px)
    (wy : (Z.dual a₀).Window o₀ o₁ py) :
    (D).reading u₀ v₀ (incl h (Catalogue.point F menu w₁)) =
    (D).reading u₀ v₀ (incl h (Catalogue.point F menu w₀)) := by
  have regular : Z.Retained a₀ :=
    (Z.primal a₀).retained_of_regular R.f (S).kill (Z.dual a₀)
      ((D).sites u₀ v₀) (fun w => ⟨_,_,reg.usual ⟨w.val,sub w.property⟩⟩)
  have source := Z.source_at a₀ depth apart prec hs ok norm extra odd regular
  exact (D).puncture_on u₀ v₀ R.f (S).kill (Z.primal a₀) (Z.dual a₀) _ _
    (Z.matchesPair a₀) w₀ w₁ sel₀ sel₁ px py places inc hi low high
    (fun e => diff (apart _ e)) (Z.ontoX a₀) (Z.ontoY a₀) source Z.rotation
    reg sub wx wy

end Lifts.Pair
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lifts.Pair.rotation
#print axioms QAProbe.Ledger.Lifts.Pair.compare_on
