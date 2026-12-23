import MRField.Release.QACornerHybrid
import MRField.Release.QACornerGoodBoundary

/-! # No change to the host length spectrum at omitted good places

The two selected tests agree on every crossed cochain of the global
primary representation. This is enough to identify the kernels at all
orders before using the comparison maps for a change of lattice.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
namespace QACorner
open MRField MRField.Arch MRField.Orbit MRField.LiftGap MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
open scoped Classical

def KernelMatch.comp {M N W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup W]
    {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W}
    (a : KernelMatch D E) (b : KernelMatch E F) : KernelMatch D F where
  j := a.j.comp b.j
  inj := a.inj.comp b.inj
  comm x := (congrArg a.j (b.comm x)).trans (a.comm (b.j x))
  full n x h := by
    obtain ⟨u,rfl⟩ := a.full n x h
    obtain ⟨v,rfl⟩ := b.full n u ((a.killed n u).mp h)
    exact ⟨v,rfl⟩

namespace Kummer
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t : ℕ} [Fact p.Prime] (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    (S : Set (FinPlace (number K))) (o e : Point)
local notation "X" => AddCommGroup.primaryComponent (Change.fibre A p t K) p
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "L" => Primary.stable p (Ramified.stable ram)
local notation "β" => Primary.action p (Change.model A φ hc)
local notation "rules" => fun i : site K o e => hybrid A φ hc S o e (Subtype.val i)
local notation "τ" => maps (K := K) o e

def Outside : Prop :=
  ∀ i ∈ Point.places K o e, ¬ Keep S o e i →
    Good.sound A p i.1 ∧ Good.Frobenius A p i.1 ∧
    ∀ g : Point.group K i, g.val ∈ inertia i.1.val → φ (Point.map K i g) = 1

abbrev combined := LocalRule.allowed β τ rules
abbrev combinedOp : AddMonoid.End (combined A φ hc S o e) :=
  LocalRule.parameter β τ rules L

variable (ok : Outside A φ S o e)

include ok in
theorem combined_iff {x : SAV.GK K → X} :
    x ∈ combined A φ hc S o e ↔ x ∈ ambient A φ hc o e := by
  have eq (hx : (β).crossed x) (i : site K o e) :
      x ∘ τ i ∈ (hybrid A φ hc S o e i.val).test ↔
        x ∘ τ i ∈ (original A φ hc i.val).test := by
    unfold hybrid
    split
    · exact Iff.rfl
    · obtain ⟨good,fro,off⟩ := ok i.val i.property ‹_›
      exact (good_iff A φ hc (r := i.val.1) i.val.2 good fro off hx).symm
  exact ⟨fun h => ⟨h.1,fun i => (eq h.1 i).mp (h.2 i)⟩,
    fun h => ⟨h.1,fun i => (eq h.1 i).mpr (h.2 i)⟩⟩

def matchCombined (odd : 2 < p) (ok : Outside A φ S o e) :
    KernelMatch (Change.parameter A φ hc) (combinedOp A φ hc S o e) :=
  (matchHost A φ hc o e odd).comp {
    j := {
      toFun := fun x => ⟨x.val,(combined_iff A φ hc S o e ok).mp x.property⟩
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
    inj := fun _ _ h => by
      have same := congrArg Subtype.val h
      exact Subtype.ext same
    comm := fun _ => Subtype.ext rfl
    full := fun _ x _ => ⟨⟨x.val,(combined_iff A φ hc S o e ok).mpr x.property⟩,rfl⟩ }

end Kummer
end QACorner
#print axioms QACorner.KernelMatch.comp
#print axioms QACorner.Kummer.combined_iff
#print axioms QACorner.Kummer.matchCombined
