import MRField.FullTarget
import MRField.Release.QAInterpComponentLocal
import MRField.Release.QAInterpWorkingTorsion

/-! Recover equivariance on the whole quotient from its action on
compatible digits. Every point of the source component lies in a
finite level by primary torsion. The transferred digit there is the
image of the source digit before any choice of a component basis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8800
namespace QAProbe.Ledger
open MRField MRField.Orbit SAV MRScout.Lattice MRChecks.Power Finset QAInterp
open MRField.FinitePair.Transfer
attribute [local instance 5000] pieceAdd pieceModule
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t d : ℕ} [hp : Fact p.Prime] (P : QADuality.Piece A p t)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    (f : Scale P.proj.operator E d)
    (back : ∀ x, f.back (f.out x) = (P.proj.operator^d) x)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
    {β : DiscreteAction (GK k) N}
local notation "π" => Coeff.pi p t
local notation "r" => componentReadings P
local notation "V" => lattice r f
local notation "read" => readings r f back (QADuality.Piece.surjective P)
local notation "ram" => ramified p t (pointAction A k) φ hc

include hc in
theorem represent (x : P.proj.e.range) : ∃ n y, (r).value n y = x := by
  obtain ⟨z,rfl⟩ := P.proj.scale.onto x
  obtain ⟨n,hn⟩ := primary_power ram z
  have hz := (Primary.killed p).mpr hn
  exact ⟨n,(r).onto n _ ((P.proj.scale.out_pow n z).symm.trans
    ((congrArg P.proj.scale.out hz).trans (map_zero _)))⟩

variable (ρ : GK k →* Module.End (Coeff.O p t) ↥(lattice (componentReadings P) f))
    (stable : ∀ g y, (ρ g y).val = P.representation g y.val)

include stable in
theorem map_move (g : GK k) (y : P.lattice) :
    ρ g (move r f y) = move r f (P.representation g y) :=
  Subtype.ext ((stable _ _).trans (map_smul (P.representation g) (π^d) y))

include stable in
theorem equivariant
    (act : ∀ g n y, (read).value n (scalar p t (φ g)⁻¹ • ρ g y) =
      β.act g ((read).value n y))
    (g : GK k) (x : P.proj.e.range) :
    f.out ((P.action φ hc).act g x) = β.act g (f.out x) := by
  obtain ⟨n,y,rfl⟩ := represent P φ hc x
  have h := act g n (move r f y)
  have eq : move r f (scalar p t (φ g)⁻¹ • P.representation g y) =
      scalar p t (φ g)⁻¹ • ρ g (move r f y) :=
    (map_smul (move r f) (scalar p t (φ g)⁻¹) (P.representation g y)).trans
      (congrArg (fun a : V => scalar p t (φ g)⁻¹ • a) (map_move P f ρ stable g y).symm)
  have key := (congrArg ((read).value n) eq).trans h
  exact (congrArg f.out (P.component_act φ hc g n y).symm).trans
    ((at_move r f n _).symm.trans (key.trans
      (congrArg (β.act g) (at_move r f n y))))

end QAProbe.Ledger
#print axioms QAProbe.Ledger.represent
#print axioms QAProbe.Ledger.map_move
#print axioms QAProbe.Ledger.equivariant
