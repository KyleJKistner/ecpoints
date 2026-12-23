import MRField.Release.QAProbeLedgerLift
import MRField.Release.QAProbeLedgerCut

/-! Read the proper cuts on the final tower. The comparison with
the recorded residual digit uses the very same division map as the
host test, even when its dual normalization has positive exponent. -/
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
section
variable {M : ℕ} {j : Fin l} {J' : Finset (Fin l)} {G : QAInterp.Grid k p m t l M}
    {V N : Type} [AddCommGroup V] [Module (Coeff.O p t) V] [AddCommGroup N]
    {u v : Fin l → Fin M} {b : Bool} {δ : AddMonoid.End N}
    {α : DiscreteAction (SAV.GK k) N} {Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) V}
    {τ : SAV.GK k →* Module.End (Coeff.O p t) V}
    {sα : α.stable δ}

private theorem on_top (q : QACorner.Readings π V δ) (out : j ∉ J')
    (sl : Z.a = QAInterp.slope G u v (actSign p t b))
    (ba : Z.base = QAInterp.base G u v (actSign p t b) τ ∅)
    (h : ∀ g n y, α.act g (q.value n y) = q.value n
      (scalar p t (atVertex G u v b (insert j J') g)⁻¹ • τ g y)) :
    q.Compatible Z α := by
  intro g n y
  rw [sl,ba,upper_weight τ out]
  exact h g n y

private theorem on_base (X : QACorner.Projection Z sα)
    (ba : Z.base = QAInterp.base G u v (actSign p t b) τ ∅)
    (g : SAV.GK k) (x : V) (eq : τ g x = x) :
    X.red (Z.base g x) = X.red x := by
  rw [ba,QAInterp.base,LinearMap.smul_apply,eq,QAInterp.weight,
    ← QAInterp.digit_eq,add_smul,one_smul,mul_smul,map_add,X.red_pi,add_zero]

end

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

theorem slope (g : SAV.GK k) (i : Fin l) :
    Z.Z.a g i = slopeAt F j ht side z₀ v₀ (Arch.group k g) i := by
  rw [Z.realization.slope_eq,grid_slope,MulEquiv.symm_apply_apply]

theorem slope_continuous (i : Fin l) :
    IsLocallyConstant (fun g => Z.Z.digit (QACorner.residue p t) g i) := by
  simp only [QACorner.Facets.digit,Z.slope]
  exact ((slope_lc F j ht side z₀ v₀ i).comp_continuous
    (Arch.continuous_group k)).comp (QACorner.residue p t)

variable {α : DiscreteAction (SAV.GK k) C₀.M} (sα : α.stable C₀.δ)
    (top : (C₀.working c₀).AtVertex F j ht side Y u v J' α)

include top in
theorem compatible : C₀.q.Compatible Z.Z α := by
  exact on_top C₀.q T.cut.out Z.realization.slope_eq Z.realization.base_eq top

def projection : QACorner.Projection Z.Z sα := C₀.q.projection sα (Z.compatible top)

theorem coeff {H : Finset (Fin l)} (hh : H ⊂ insert j J') (g : SAV.GK k)
    (h : T.cut.raw g H ∈ L) :
    (D).coeff z₀ v₀ (Arch.group k g) H = C₀.ξ ((Z.projection sα top).table g H) := by
  rw [Column.coeff,MulEquiv.symm_apply_apply,QACorner.Projection.table,projection,
    C₀.q.first,Z.raw hh g h,C₀.digit]
  exact Column.decode_eq D #H (y := ⟨_,h⟩) (congrFun (raw_cut F P side c₀ B ρ T hh) g)

theorem inert_base {g : SAV.GK k} (hg : QAInterp.Quiet A p g) (y : C₀.toLat.space) :
    (Z.projection sα top).red (Z.Z.base g y) = (Z.projection sα top).red y := by
  have inv : C₀.toLat.rep g y = y := by
    apply Subtype.ext
    exact Subtype.ext (quiet_rep A g hg y.val.val)
  exact on_base _ Z.realization.base_eq g y inv

theorem quiet (kill : ∀ x : level C₀.δ 1, p • x = 0) (S : Set (Site k))
    (inside : ∀ H ⊆ J', ∀ g, T.cut.raw g H ∈ L)
    (silent : ∀ g ∈ inertiaSet S, ∀ H ⊆ J', (D).coeff z₀ v₀ g H = 0) :
    (Z.projection sα top).oldQuiet kill S := by
  let _ := AddCommGroup.zmodModule kill
  let _ := MRScout.Scalar.action (level.action 1 sα)
  let _ := MRScout.Scalar.action (level.action (1+(#J'+1)) sα)
  intro ℓ hl ι hv g hg
  apply QACorner.Poly.ext
  intro I hi
  rw [map_zero]
  refine ((Z.projection sα top).levels.old_coeff (QACorner.localMap (k := k) ι g) hi).trans ?_
  apply C₀.ξ.injective
  rw [map_zero]
  have hx := Z.coeff sα top (Shape.proper T.cut.out hi)
    (QACorner.localMap (k := k) ι g) (inside I hi _)
  have eq : Arch.group k (QACorner.localMap (k := k) ι g) = resK (Arch.number k) ι g :=
    (Arch.group k).apply_symm_apply _
  rw [eq] at hx
  exact hx.symm.trans (silent _ ⟨⟨ℓ,hl.out⟩,ι,hv,g,hg,rfl⟩ I hi)

end Lift.Carried
end QAProbe.Ledger
#print axioms QAProbe.Ledger.Lift.Carried.slope
#print axioms QAProbe.Ledger.Lift.Carried.slope_continuous
#print axioms QAProbe.Ledger.Lift.Carried.compatible
#print axioms QAProbe.Ledger.Lift.Carried.projection
#print axioms QAProbe.Ledger.Lift.Carried.coeff
#print axioms QAProbe.Ledger.Lift.Carried.inert_base
#print axioms QAProbe.Ledger.Lift.Carried.quiet
