import MRField.Release.QAProbeLedgerProjection
import MRField.Release.QAProbeLedgerOccurs

/-! Pairing the two actual candidate lifts. Read the covered scaled
cuts on the two compatible towers. The result is the scalar chosen
by the installed design on the whole absolute Galois group. -/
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

structure Lifts where
  left : Lift (P w false) T.x
  right : Lift (P w true) T.y

namespace Lifts
variable {P d T} (C₀ : Lifts P d T) (view : d.View) (ht : t ≤ m)

def shape : Native.Shape A m t (view.plan T) where
  z := view.z
  o := view.o
  z_out := view.z_out
  o_out := view.o_out
  diff := view.different
  ht := ht
  sign := false
  left := C₀.left.working c₀
  right := C₀.right.working c₁

variable {F} {M N : ℕ} {E : ByOption F} {Y : F.Matrix M} {u v : Fin l → Fin M}

structure Pair where
  tables : Tables F P d view.z ht E Y u v (view.K.erase view.z) N
  inside : ∀ H ⊂ insert view.z (view.K.erase view.z), tables.Inside H
  first : C₀.left.Carried tables.first
  second : C₀.right.Carried tables.second

theorem paired (Z : Tables F P d view.z ht E Y u v (view.K.erase view.z) N)
    (inside : ∀ H ⊂ insert view.z (view.K.erase view.z), Z.Inside H) :
    Nonempty (C₀.Pair (E := E) (Y := Y) (u := u) (v := v) (N := N) view ht) := by
  obtain ⟨X⟩ := C₀.left.carry Z.first (fun H h g => (inside H h g).1)
  obtain ⟨Z'⟩ := C₀.right.carry Z.second (fun H h g => (inside H h g).2)
  exact ⟨⟨Z,inside,X,Z'⟩⟩

namespace Pair
variable {C₀ view ht} {R : (C₀.shape view ht).Form}
    (Z : C₀.Pair (E := E) (Y := Y) (u := u) (v := v) (N := N) view ht)
    (a₀ : (C₀.shape view ht).Actions R F Y u v)

local notation "W₀" => view.plan T
local notation "D" => design F P d T view
local notation "S" => C₀.shape view ht
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "G₀" => GK (Arch.number k)

abbrev primal := Z.first.projection a₀.sx a₀.first
abbrev dual := Z.second.projection a₀.sy a₀.second

theorem first_entry (g : SAV.GK k) (H : Finset (Fin l)) (hh : H ⊆ view.K.erase view.z) :
    C₀.left.ξ ((Z.primal a₀).table g H) =
      (Ledger.primal F P d T).coeff u₀ v₀ (Arch.group k g) H :=
  (Z.first.coeff a₀.sx a₀.first (Shape.proper view.z_out hh) g
    (Z.inside H (Shape.proper view.z_out hh) g).1).symm

theorem second_entry (g : SAV.GK k) (H : Finset (Fin l)) (hh : H ⊆ view.K.erase view.z) :
    C₀.right.ξ ((Z.dual a₀).table g H) =
      (Ledger.dual F P d T).coeff u₀ v₀ (Arch.group k g) H :=
  (Z.second.coeff a₀.sy a₀.second (Shape.proper view.z_out hh) g
    (Z.inside H (Shape.proper view.z_out hh) g).2).symm

theorem entries (g : SAV.GK k) (H : Finset (Fin l)) (hh : H ⊆ view.K.erase view.z) :
    (C₀.left.ξ ((Z.primal a₀).table g H),C₀.right.ξ ((Z.dual a₀).table g H)) =
      entry F P d T u₀ v₀ (Arch.group k g) H :=
  congrArg₂ Prod.mk (Z.first_entry a₀ g H hh) (Z.second_entry a₀ g H hh)

theorem matchesPair :
    Matches (W := W₀) (z := view.z) (t := t)
      (F := Z.first.Z) (F' := Z.second.Z) R.f (S).kill
      (Z.primal a₀) (Z.dual a₀) (S).left.ξ (S).right.ξ ((D).val u₀ v₀) :=
  ⟨R.pairing,Z.entries a₀⟩

theorem ontoX : Function.Surjective (Z.primal a₀).red :=
  LevelSide.onto (L := a₀.sx) C₀.left.q (Z.first.compatible a₀.first)

theorem ontoY : Function.Surjective (Z.dual a₀).red :=
  LevelSide.onto (L := a₀.sy) C₀.right.q (Z.second.compatible a₀.second)

abbrev Source := (Z.primal a₀).Source R.f (S).kill (Z.dual a₀) ((D).sites u₀ v₀)
abbrev Retained := (Z.primal a₀).oldPlaces R.f (S).kill (Z.dual a₀) ((D).sites u₀ v₀)

def box (src : Z.Source a₀) : (D).BoxAt u₀ v₀ :=
  (Z.matchesPair a₀).build (Z.ontoX a₀) (Z.ontoY a₀) src

theorem selected (g : G₀) :
    (D).reading u₀ v₀ g =
      (Z.primal a₀).oldPrimitive R.f (S).kill (Z.dual a₀) ((D).sites u₀ v₀)
        ((Arch.group k).symm g) :=
  (Z.matchesPair a₀).selected _ g

end Pair
end Lifts
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lifts.shape
#print axioms QAProbe.Ledger.Lifts.paired
#print axioms QAProbe.Ledger.Lifts.Pair.first_entry
#print axioms QAProbe.Ledger.Lifts.Pair.second_entry
#print axioms QAProbe.Ledger.Lifts.Pair.entries
#print axioms QAProbe.Ledger.Lifts.Pair.matchesPair
#print axioms QAProbe.Ledger.Lifts.Pair.ontoX
#print axioms QAProbe.Ledger.Lifts.Pair.ontoY
#print axioms QAProbe.Ledger.Lifts.Pair.box
#print axioms QAProbe.Ledger.Lifts.Pair.selected
