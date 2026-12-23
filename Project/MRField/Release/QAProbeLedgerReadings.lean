import MRField.Release.QAProbeLedgerRegion
import MRField.Release.QAProbeLedgerCompare

/-! From the two gap windows and the arithmetic regions to equality
on the exact marked representatives. Use the points fixed by the
pointers, with the enlarged support only in the local tests. -/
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


open MRScout.Orient MRScout.Orientation
variable {hn : 1 < p^(m+1)} {menu : Catalogue K}
    (w₀ w₁ : F.Marked hn view.z (Catalogue.marks F menu))
    (sel₀ : Chosen w₀ p) (sel₁ : Chosen w₁ p)
    [Module.Finite (ZMod p) (view.plan T).V] [Module.Finite (ZMod p) (view.plan T).W]
local notation "p₀" => QACorner.point sel₀.point
local notation "p₁" => QACorner.point sel₁.point
local notation "tx" => leftTests a₀ L o₀ o₁
local notation "ty" => rightTests a₀ L' o₀ o₁

theorem readings (inc : menu.Includes (D).singles) (hi : i ≠ 0)
    (odd : Odd p) (depth : Depth P d)
    (hs : badPlaces A p ⊆ s.S)
    (ready : QACorner.Ready A s (1+max L.d L'.d))
    (ok : NormalOptions F ht E)
    (dist : QACorner.Rows.Distinct F Y u v view.z J₀)
    (cl : QACorner.Rows.Colors F Y u v view.z J₀)
    (px : C₀.left.Budget q) (py : C₀.right.Budget q) (prec : l+q ≤ N)
    (norm : Normal F P d E N u₀ view.z)
    (cp : ∀ j, Kummer.Keep places o₀ o₁ j → Z.CupsAt a₀ L L' j)
    (extra : Away F P d T view u₀ v₀)
    (low : F.unmark hn view.z (Catalogue.marks F menu) w₀ = (u₀) view.z)
    (high : F.unmark hn view.z (Catalogue.marks F menu) w₁ = (v₀) view.z)
    (pt₀ : o₀ = p₀) (pt₁ : o₁ = p₁)
    (wx : (X₀).Window o₀ o₁ tx) (wy : (Y₀).Window o₀ o₁ ty) :
    (D).reading u₀ v₀ (incl h (Catalogue.point F menu w₁)) =
    (D).reading u₀ v₀ (incl h (Catalogue.point F menu w₀)) := by
  have reg := Z.region a₀ L L' ready ok dist cl px py prec norm cp
  refine Z.compare_on a₀ w₀ w₁ sel₀ sel₁ tx ty places inc hi odd depth dist.apart prec hs
    ok norm extra low high (dist.change view.z (mem_insert_self _ _)) ?_
    ((D).sites_sub Y u v) ?_ ?_
  · exact (congrArg₂ (fun x y => (X₀).Region R.f (S).kill Y₀ places x y tx ty) pt₀ pt₁).mp reg
  · exact (congrArg₂ (fun x y => (X₀).Window x y tx) pt₀ pt₁).mp wx
  exact (congrArg₂ (fun x y => (Y₀).Window x y ty) pt₀ pt₁).mp wy

end Lifts.Pair
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lifts.Pair.readings
