import MRField.Release.QAProbeLedgerProjection
import MRField.Release.QAProbeLedgerZero

/-! At the omitted direction the old reduction has trivial action
on full inertia. A selected shift at the one test element therefore
annihilates the old coefficients on every prolongation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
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
variable (P : QADuality.Piece A p t) (side : Bool) (c₀ : P.lattice) (B : ℕ)
    {R : Type} [AddCommGroup R] [Module (ZMod p) R]
    {L : Submodule (Coeff.O p t) ↥P.lattice}
    (ρ : MRChecks.Generators.Reduction (p := p) (Coeff.pi p t) L R)

open MRScout MRScout.Tower MRScout.Scalar MRField.Orbit
open MRScout.Reduction QACorner Inflation
namespace Lift.Carried
variable {P ρ F side c₀ B} {C₀ : Lift P ρ}
    {M n : ℕ} {j : Fin l} {ht : t ≤ m} {E : ByOption F} {Y : F.Matrix M}
    {u v : Fin l → Fin M} {J' : Finset (Fin l)}
    {T : ScaledTable F j ht E Y u v J' side P c₀ B n}
    (Z : C₀.Carried T)

local notation "G₀" => GK (Arch.number k)
local notation "z₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "D" => column F P side c₀ B ρ

variable {α : DiscreteAction (SAV.GK k) C₀.M} (sα : α.stable C₀.δ)
    (top : (C₀.working c₀).AtVertex F j ht side Y u v J' α)
    (kill : ∀ x : level C₀.δ 1, p • x = 0)

abbrev oldSide : Side G₀ (Coeff.pi p t) p j J' R :=
  LevelSide.make (Z.projection sα top) C₀.ξ kill
    (LevelSide.onto (L := sα) C₀.q (Z.compatible top))

local notation "X" => Z.oldSide sα top kill

theorem read (g : G₀) (H : Finset (Fin l)) (hh : H ⊆ J')
    (mem : T.cut.raw ((Arch.group k).symm g) H ∈ L) :
    (X).read ((X).cochain g) H = (D).coeff z₀ v₀ g H := by
  have h := Z.coeff sα top (Shape.proper T.cut.out hh) ((Arch.group k).symm g) mem
  rw [MulEquiv.apply_symm_apply] at h
  exact (LevelSide.read _ _ _ _ _ hh).trans h.symm

theorem idle (hs : badPlaces A p ⊆ s.S)
    {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ.val)
    (eq : finPlace (Arch.number k) ι = F.prime ((z₀) j))
    (g : G₀) (hg : g ∈ inertiaAt (Arch.number k) ι) (x : (X).M) : g • x = x := by
  have quiet := good_outside A p hs (F.outside ((z₀) j)) ℓ ι eq g hg
  have he (b : Fin l) (hb : b ∈ J') : (X).box.scalar ((X).box.a g b) =
      if b = j then ((0 : ℤ) : ZMod p) else 0 := by
    change residue p t (Z.Z.a ((Arch.group k).symm g) b) = _
    rw [Z.slope,MulEquiv.apply_symm_apply,slope_fixed F j ht side ι z₀ v₀ eq hg b
      (fun e => T.cut.out (e ▸ hb))]
    simp
  apply sub_eq_zero.mp
  apply (X).box.unique
  intro H hh
  rw [QAProbe.Box.one_shift (X).box (X).sur g (Z.inert_base sα top quiet) j 0 he x hh]
  simp

include Z sα top kill in
theorem full (hs : badPlaces A p ⊆ s.S) (ok : NormalOptions F ht E)
    (inside : ∀ H ⊆ J', ∀ g, T.cut.raw g H ∈ L)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    {q r₀ : ℕ} (prec : l+q ≤ n) (depth : multiples π r₀ (↥P.lattice) ≤ L)
    (cost : r₀ + 1 ≤ q) (norm : selected F P side c₀ B E n q z₀ j)
    {ℓ : Nat.Primes} (ι : qbar →+* Qpbar ℓ.val)
    (eq : finPlace (Arch.number k) ι = F.prime ((z₀) j))
    (g : G₀) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    ∀ H ⊆ J', (D).coeff z₀ v₀ g H = 0 := by
  let τ := Arch.group k (optionMark F E Y j (u j))
  have h0 : (X).cochain τ = 0 := by
    apply (X).vanish
    intro H hh
    exact (Z.read sα top kill τ H hh (inside H hh _)).trans
      (Ledger.zero ρ T (Shape.proper T.cut.out hh) apart prec j norm (u j) depth cost)
  have he := Inertia.at_all (X).cochain (MRChecks.Expansion.crossed (X).box)
    (LevelSide.continuous _ _ _ _ Z.continuous) _ _ (ok j ((z₀) j)).1
    (fun ι eq => Z.idle sα top kill hs ι eq) h0 ι eq hg
  intro H hh
  rw [← Z.read sα top kill _ H hh (inside H hh _),he]
  simp [Side.read,QAProbe.Box.coord,hh]

end Lift.Carried
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lift.Carried.read
#print axioms QAProbe.Ledger.Lift.Carried.idle
#print axioms QAProbe.Ledger.Lift.Carried.full
