import MRField.Release.QAProbeLedgerPair
import MRField.Release.QAProbeLedgerInertia
import MRField.Release.QAProbeLedgerExtra

/-! Produce the old Source for the two recorded test reductions.
The z inertia is controlled by the chosen tone, the o inertia by
one larger integral face, and all other places by the reserve. -/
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


def Normal (E : ByOption F) (N : ℕ) (u : F.Vertex) (i : Fin l) :=
  selected F (P w false) false c₀ B E N q u i ∧
  selected F (P w true) true c₁ B E N q u i

structure Depth : Prop where
  left : MRChecks.Scored.depth (modules P l q n w).left d.T
  right : MRChecks.Scored.depth (modules P l q n w).right d.T
  cost : n+1 ≤ q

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

theorem opposite (g : SAV.GK k) (i : Fin l) :
    Z.second.Z.digit (QACorner.residue p t) g i = - Z.first.Z.digit (QACorner.residue p t) g i := by
  have h₀ := congrArg (QACorner.residue p t) (Z.first.slope g i)
  have h₁ := congrArg (QACorner.residue p t) (Z.second.slope g i)
  have mid := slopeAt_other F view.z ht false u₀ v₀ (QACorner.residue p t)
    (residue_pi p t) (Arch.group k g) i
  exact h₁.trans (mid.trans (congrArg Neg.neg h₀.symm))

theorem source (odd : Odd p) (silent : (D).Silent u₀ v₀) (retained : Z.Retained a₀) :
    Z.Source a₀ where
  support := (D).support u₀ v₀ odd
  paired := a₀.paired
  opposite g i _ := Z.opposite g i
  continuousX := Z.first.continuous
  continuousY := Z.second.continuous
  switch := Z.first.slope_continuous view.z
  unramifiedX := Z.first.quiet a₀.sx a₀.first (S).kill _
    (fun H h g => (Z.inside H (Shape.proper view.z_out h) g).1)
    (fun g hg H h => congrArg Prod.fst (silent g hg H h))
  unramifiedY := Z.second.quiet a₀.sy a₀.second (Residue.dual_exponent R.f (S).kill) _
    (fun H h g => (Z.inside H (Shape.proper view.z_out h) g).2)
    (fun g hg H h => congrArg Prod.snd (silent g hg H h))
  retained := retained

variable (depth : Depth P d) (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (prec : l + q ≤ N)
include Z depth apart prec

theorem normalized (i : Fin l) (norm : Normal F P d E N u₀ i) (b₀ : Fin M)
    (H : Finset (Fin l)) (hh : H ⊆ (W₀).J) :
    (D).val u₀ v₀ (Arch.group k (optionMark F E Y i b₀)) H = 0 := by
  have proper := Shape.proper view.z_out hh
  exact Prod.ext
    (Ledger.zero T.x Z.tables.first proper apart prec i norm.1 b₀
      (MRChecks.Scored.floor _ _ depth.left d.c d.B) depth.cost)
    (Ledger.zero T.y Z.tables.second proper apart prec i norm.2 b₀
      (MRChecks.Scored.floor _ _ depth.right d.c d.B) depth.cost)

variable (hs : badPlaces A p ⊆ s.S) (ok : NormalOptions F ht E)
    (norm : Normal F P d E N (F.corner Y u) view.z)
include a₀ hs ok norm

theorem at_z {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ.val)
    (eq : finPlace (Arch.number k) ι = F.prime ((u₀) view.z))
    (g : G₀) (hg : g ∈ inertiaAt (Arch.number k) ι)
    (H : Finset (Fin l)) (hh : H ⊆ (W₀).J) :
    (D).val u₀ v₀ g H = 0 :=
  Prod.ext
    (Z.first.full a₀.sx a₀.first (S).kill hs ok
      (fun H h g => (Z.inside H (Shape.proper view.z_out h) g).1) apart prec
      (MRChecks.Scored.floor _ _ depth.left d.c d.B) depth.cost norm.1 ι eq g hg H hh)
    (Z.second.full a₀.sy a₀.second (Residue.dual_exponent R.f (S).kill) hs ok
      (fun H h g => (Z.inside H (Shape.proper view.z_out h) g).2) apart prec
      (MRChecks.Scored.floor _ _ depth.right d.c d.B) depth.cost norm.2 ι eq g hg H hh)

theorem source_at (extra : Away F P d T view u₀ v₀) (odd : Odd p) (retained : Z.Retained a₀) :
    Z.Source a₀ :=
  Z.source a₀ odd (silent F P d T view u₀ v₀ hs extra
    (fun ι eq g hg H hh => Z.at_z a₀ depth apart prec hs ok norm ι eq g hg H hh)) retained

end Lifts.Pair
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lifts.Pair.opposite
#print axioms QAProbe.Ledger.Lifts.Pair.source
#print axioms QAProbe.Ledger.Lifts.Pair.normalized
#print axioms QAProbe.Ledger.Lifts.Pair.at_z
#print axioms QAProbe.Ledger.Lifts.Pair.source_at
