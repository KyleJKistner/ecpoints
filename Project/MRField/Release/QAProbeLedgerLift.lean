import MRField.Release.QAProbeLedgerColumn
import MRField.ScaledPieceTable
import MRField.Release.QAProbeNativeIdle

/-! Transfer the coefficients in one scored lattice to the lattice
carrying the actual tower. The homothety on the saturated piece and
the power divided out of the target need not coincide. -/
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

structure Lift (ρ : MRChecks.Generators.Reduction (p := p) (Coeff.pi p t) L R) where
  toLat : QAInterp.Working P
  offset : ℕ
  exponent : ℕ
  move : L →ₗ[Coeff.O p t] toLat.space
  scale : ∀ x : L, (Coeff.pi p t)^offset • x.val =
    (Coeff.pi p t)^exponent • (move x).val
  M : Type
  [add : AddCommGroup M]
  δ : AddMonoid.End M
  q : QACorner.Readings (Coeff.pi p t) toLat.space δ
  ξ : level δ 1 ≃+ R
  digit : ∀ x, ξ (q.cut 1 (move x)) = ρ.val x

attribute [instance] Lift.add

namespace Lift
variable {P ρ F side c₀ B} (C₀ : Lift P ρ)

def working (c₀ : P.lattice) : Native.Working A p t R where
  P := P
  shift := c₀
  h := C₀.exponent
  U := C₀.toLat.space
  inc := C₀.toLat.space.subtype
  inj := Subtype.val_injective
  ρ := C₀.toLat.rep
  stable _ _ := rfl
  depth := C₀.toLat.loss
  inside z := ⟨⟨_,C₀.toLat.inside ⟨z,rfl⟩⟩,rfl⟩
  M := C₀.M
  δ := C₀.δ
  q := C₀.q
  ξ := C₀.ξ

def up : (↥P.lattice) →ₗ[Coeff.O p t] (↥P.lattice) := π^C₀.offset • LinearMap.id

theorem equiv (g : SAV.GK k) (x : P.lattice) :
    C₀.up (P.representation g x) = P.representation g (C₀.up x) :=
  (map_smul (P.representation g) (π^C₀.offset) x).symm

variable {M n : ℕ} {j : Fin l} {ht : t ≤ m} {E : ByOption F} {Y : F.Matrix M}
    {u v : Fin l → Fin M} {J' : Finset (Fin l)}
    (T : ScaledTable F j ht E Y u v J' side P c₀ B n)
local notation "D₀" => insert j J'
local notation "G₀" => matrixGrid F j ht Y

abbrev pushed := T.cut.push C₀.up P.representation P.regular C₀.equiv

structure Carried where
  Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) C₀.toLat.space
  realization : (C₀.pushed T).Realizes C₀.toLat.space.subtype C₀.toLat.rep C₀.exponent Z

theorem carry (mem : ∀ H ⊂ D₀, ∀ g, T.cut.raw g H ∈ L) :
    Nonempty (C₀.Carried T) := by
  have fit : QAInterp.Scaled.Fits π C₀.exponent LinearMap.id C₀.toLat.space.subtype
      (shifted G₀ u v (actSign p t side) P.representation
        (fun H g => C₀.up ((π^B • P.values side G₀ u v H) g)) (C₀.up c₀)) D₀ := by
    apply (QAInterp.Scaled.fits_iff π C₀.exponent LinearMap.id C₀.toLat.space.subtype _ D₀
      P.regular (C₀.pushed T).raw (C₀.pushed T).read).mpr
    intro g H hh
    exact ⟨C₀.move ⟨_,mem H hh g⟩,C₀.scale ⟨_,mem H hh g⟩⟩
  obtain ⟨Z,rz⟩ := (C₀.pushed T).to_lattice _ C₀.toLat.rep Subtype.val_injective
    (fun _ _ => rfl) fit
  exact ⟨⟨Z,rz⟩⟩

namespace Carried
variable {C₀ T} (Z : C₀.Carried T)

theorem raw {H : Finset (Fin l)} (hh : H ⊂ D₀) (g : SAV.GK k)
    (h : T.cut.raw g H ∈ L) : Z.Z.raw g H = C₀.move ⟨_,h⟩ := by
  apply Subtype.ext
  apply P.regular C₀.exponent
  exact (Z.realization.coeff g H (Finset.ssubset_iff_subset_ne.mp hh).1).symm.trans
    (C₀.scale ⟨_,h⟩)

theorem continuous : Z.Z.continuous := by
  intro H hh q g
  filter_upwards [T.continuous H hh (C₀.exponent+(q+C₀.toLat.loss)) g] with g' he
  have eq (g : SAV.GK k) :
      C₀.up (MRChecks.Interpolation.eval π (T.cut.raw g) H) =
        π^C₀.exponent • (MRChecks.Interpolation.eval π (Z.Z.raw g) H).val :=
    QAInterp.Scaled.evaluation C₀.up C₀.toLat.space.subtype D₀ _ _ Z.realization.coeff g H
      (Finset.ssubset_iff_subset_ne.mp hh).1
  exact Native.Relative.digits P.regular C₀.up C₀.toLat.space.subtype Subtype.val_injective
    (e := C₀.toLat.loss)
    (fun z => ⟨⟨_,C₀.toLat.inside ⟨C₀.up z,rfl⟩⟩,rfl⟩)
    (le_refl (C₀.exponent+(q+C₀.toLat.loss))) he (by
      change C₀.up (MRChecks.Interpolation.eval π (T.cut.raw g') H -
        MRChecks.Interpolation.eval π (T.cut.raw g) H) = _
      exact (map_sub C₀.up _ _).trans
        ((congrArg₂ (fun x y : P.lattice => x-y) (eq g') (eq g)).trans
          (smul_sub (π^C₀.exponent) (MRChecks.Interpolation.eval π (Z.Z.raw g') H).val
            (MRChecks.Interpolation.eval π (Z.Z.raw g) H).val).symm))

end Carried
end Lift
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lift.working
#print axioms QAProbe.Ledger.Lift.equiv
#print axioms QAProbe.Ledger.Lift.carry
#print axioms QAProbe.Ledger.Lift.Carried.raw
#print axioms QAProbe.Ledger.Lift.Carried.continuous
