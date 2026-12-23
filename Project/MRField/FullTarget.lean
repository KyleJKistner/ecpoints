import MRField.ScaleTarget
import MRField.Release.QACornerFactors
import MRField.Release.ScoutLatTransport

/-! # Completeness, detection and actual coordinate changes of the opposite tower -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace MRField.FinitePair.Transfer
open QACorner MRChecks.Power MRScout.Lattice
open scoped Classical
variable {p t b : ℕ} [Fact p.Prime] {U M N : Type} [AddCommGroup U]
    [Module (Coeff.O p t) U] [AddCommGroup M] [AddCommGroup N]
    {D : AddMonoid.End M} {E : AddMonoid.End N}
    (q : QACorner.Readings (Coeff.pi p t) U D) (f : Scale D E b)
local notation "π" => Coeff.pi p t
local notation "O" => Coeff.O p t

local notation "L" => lattice q f
variable (back : ∀ x, f.back (f.out x) = (D^b) x)
    (sur : Function.Surjective D)

theorem complete (full : q.Complete) : (readings q f back sur).Complete := by
  intro y h₀ step
  have lower (n i : ℕ) : (E^i) (y (n+i)) = y n := by
    induction i with
    | zero => rw [pow_zero]; rfl
    | succ i ih => rw [pow_succ,end_mul,← Nat.add_assoc,step,ih]
  obtain ⟨x,hx⟩ := full (fun n => f.back (y n))
    (by rw [h₀,map_zero]) (fun n => (f.reverse _).symm.trans (congrArg f.back (step n)))
  have read (n : ℕ) : f.out (q.value (n+b) x) = y n := by
    rw [hx,f.turn,lower]
  have inside : x ∈ L := by
    rw [mem]
    simpa only [zero_add,h₀] using read 0
  exact ⟨⟨x,inside⟩,read⟩

theorem separates (sep : q.Separates) : (readings q f back sur).Separates := by
  intro x y eq
  apply Subtype.ext
  apply sep
  intro n
  have e := congrArg f.back (eq n)
  change f.back (f.out (q.value (n+b) x.val)) = f.back (f.out (q.value (n+b) y.val)) at e
  rwa [back,back,q.lower,q.lower] at e

theorem lattice_regular (reg : MRChecks.Power.regular π U) : MRChecks.Power.regular π ↥(lattice q f) :=
  fun n x y e => Subtype.ext (reg n (congrArg Subtype.val e))

open MRScout.Reduction MRScout.Tower
variable {Z : Type} [AddCommGroup Z] (i : Coordinates D E) (P : Family E Z) (c : ℕ)

def quotient : Scale D (parameter P c) c where
  out := (radical P c).out.comp i.iso.toAddMonoidHom
  back := i.iso.symm.toAddMonoidHom.comp (radical P c).back
  onto := (radical P c).onto.comp i.iso.surjective
  forward x := (congrArg (radical P c).out (i.send x)).trans ((radical P c).forward _)
  reverse x := (congrArg i.iso.symm ((radical P c).reverse x)).trans (i.undo _)
  turn x := by
    change (radical P c).out (i.iso (i.iso.symm ((radical P c).back x))) = _
    rw [AddEquiv.apply_symm_apply,(radical P c).turn]

theorem quotient_out (x : M) : (quotient i P c).out x = project P c (i.iso x) := rfl

theorem quotient_back (x : M) : (quotient i P c).back ((quotient i P c).out x) = (D^c) x := by
  change i.iso.symm ((radical P c).back (project P c (i.iso x))) = _
  rw [radical_back]
  exact (congrArg i.iso.symm (MRScout.Lattice.powers i.iso.toAddMonoidHom i.send c x).symm).trans
    (i.iso.symm_apply_apply _)

end MRField.FinitePair.Transfer
#print axioms MRField.FinitePair.Transfer.complete
#print axioms MRField.FinitePair.Transfer.separates
#print axioms MRField.FinitePair.Transfer.quotient_back
