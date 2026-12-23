import MRField.Release.QAProbeLedgerOutside
import MRField.Release.QAProbeLedgerOccurs

/-! The extra-coordinate comparison on candidate sheets. Either
endpoint of that edge may be the recorded anchor. In both cases only
integrality one face higher is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8200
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
variable (view : d.View) (u v : F.Vertex)
local notation "W₀" => view.plan T
local notation "D" => design F P d T view
local notation "G₀" => GK (Arch.number k)

def Extra : Prop :=
  ∀ H ⊆ (W₀).J, fits F P d T u v (insert view.o H)

theorem displaced (fit : Extra F P d T view u v)
    (g : G₀) (H : Finset (Fin l)) (hh : H ⊆ (W₀).J) :
    (D).val (face F u v {view.o}) v g H = (D).val u v g H := by
  have no : view.o ∉ H := fun h => view.o_out (hh h)
  exact Prod.ext ((primal F P d T).extra u v H no (fit H hh).1 g)
    ((dual F P d T).extra u v H no (fit H hh).2 g)

theorem extra_of_inside {M N : ℕ} {ht : t ≤ m} {E : ByOption F}
    {Y : F.Matrix M} {a₀ b₀ : Fin l → Fin M}
    (Z : Tables F P d view.z ht E Y a₀ b₀ (insert view.o (view.K.erase view.z)) N)
    (mem : ∀ H ⊆ insert view.o (view.K.erase view.z), Z.Inside H) :
    Extra F P d T view (F.corner Y a₀) (F.corner Y b₀) := by
  intro H hh
  have hz : view.z ∉ insert view.o (view.K.erase view.z) := by
    simp [view.different]
  exact Z.fit T (Shape.proper hz (insert_subset_insert view.o hh)) (mem _ (insert_subset_insert view.o hh))

structure Away where
  lower : F.Vertex
  upper : F.Vertex
  other : F.prime (lower view.o) ≠ F.prime (u view.o)
  agree : ∀ g, ∀ H ⊆ (view.plan T).J,
    (design F P d T view).val lower upper g H = (design F P d T view).val u v g H

def forward (fit : Extra F P d T view u v)
    (other : F.prime (v view.o) ≠ F.prime (u view.o)) : Away F P d T view u v where
  lower := face F u v {view.o}
  upper := v
  other := by simpa [face] using other
  agree := displaced F P d T view u v fit

def backward (x : F.Vertex) (fit : Extra F P d T view x v)
    (eq : face F x v {view.o} = u)
    (other : F.prime (x view.o) ≠ F.prime (u view.o)) : Away F P d T view u v where
  lower := x
  upper := v
  other := other
  agree g H hh := by rw [← eq]; exact (displaced F P d T view x v fit g H hh).symm

theorem off (hs : badPlaces A p ⊆ s.S) (H : Finset (Fin l)) {ℓ : Nat.Primes}
    (ι : qbar →+* Qpbar ℓ.val)
    (hout : ¬ Panel.faceSupport F u v H (finPlace (Arch.number k) ι))
    {g : G₀} (hg : g ∈ inertiaAt (Arch.number k) ι) :
    (D).val u v g H = 0 :=
  Prod.ext (outside F (P w false) false c₀ B T.x hs u v H ι hout hg)
    (outside F (P w true) true c₁ B T.y hs u v H ι hout hg)

theorem silent (hs : badPlaces A p ⊆ s.S) (extra : Away F P d T view u v)
    (quiet : ∀ {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ.val),
      finPlace (Arch.number k) ι = F.prime (u view.z) →
      ∀ g ∈ inertiaAt (Arch.number k) ι, ∀ H ⊆ (W₀).J, (D).val u v g H = 0) :
    (D).Silent u v := by
  rintro g ⟨ℓ,ι,hout,hg⟩ H hh
  by_cases hz : finPlace (Arch.number k) ι = F.prime (u view.z)
  · exact quiet ι hz g hg H hh
  by_cases ho : finPlace (Arch.number k) ι = F.prime (u view.o)
  · rw [← extra.agree g H hh]
    apply off F P d T view _ _ hs H ι _ hg
    rw [ho]
    rintro (e|⟨i,e⟩|⟨i,hi,e⟩)
    · exact prime_out F _ e
    · have hi := direction F (extra.lower i) (u view.o) (congrArg FinPlace.resPrime e)
      rw [hi] at e
      exact extra.other e
    exact view.o_out ((direction F (extra.upper i) (u view.o) (congrArg FinPlace.resPrime e)) ▸ hh hi)
  apply off F P d T view _ _ hs H ι _ hg
  rintro (he|⟨i,he⟩|⟨i,hi,he⟩)
  · exact hout (.inl he)
  · exact hout (.inr (.inl ⟨i,fun e => hz ((show i = view.z from e) ▸ he.symm),fun e => ho ((show i = view.o from e) ▸ he.symm),he⟩))
  exact hout (.inr (.inr ⟨i,hh hi,he⟩))

end QAProbe.Ledger
#print axioms QAProbe.Ledger.displaced
#print axioms QAProbe.Ledger.extra_of_inside
#print axioms QAProbe.Ledger.forward
#print axioms QAProbe.Ledger.backward
#print axioms QAProbe.Ledger.off
#print axioms QAProbe.Ledger.silent
