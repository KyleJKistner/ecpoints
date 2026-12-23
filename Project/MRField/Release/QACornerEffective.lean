import MRField.Release.QACornerSelected
import MRField.Release.QACornerReturn
import MRField.Release.QADualityPrimary

/-!
# Effective operators give returns on arbitrary local cochains

A local cochain need not come from a global Selmer class. Extend it
along the injective decomposition map for a single test, then use the
realization at its finite precision only on the original subgroup.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7600
namespace QACorner.Kummer
open MRField MRField.Arch MRField.Orbit MRScout MRScout.Selected MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
    [Algebra k K] (A : SAV.AbVar k) {p a : ℕ} [Fact p.Prime]
    (φ : SAV.GK K →* Indices p a) (hc : IsLocallyConstant φ) (i : Point)
local notation "V" => Change.fibre A p a K
local notation "H" => Point.group K i
local notation "G" => SAV.GK K
local notation "τ" => Point.map K i
local notation "d" => rule A φ hc i

theorem preserves {U : AddMonoid.End V} (h : QADuality.Preserves A φ hc U)
    {x : H → V} (hx : x ∈ (d).test) : (fun g => U (x g)) ∈ (d).test := by
  let := scalars k K
  let y : G → V := Function.extend τ x 0
  have e : y ∘ τ = x := funext fun g => (injective_localMap K i.2).extend_apply x 0 g
  have hy := (selected A φ hc i y).mp (e.symm ▸ hx)
  have hz := (selected A φ hc i (fun g => U (y g))).mpr
    (h.test (completion k K i.2) hy)
  rwa [show (fun g => U (y g)) ∘ τ = fun g => U (x g) from
    funext fun g => congrArg U (congrFun e g)] at hz

theorem effective {R : AddMonoid.End (QADuality.Tors A p a K)}
    (h : QADuality.Effective A R) : (d).Returns p R := by
  intro n x kill hx
  obtain ⟨U,hU,same⟩ := h.approx n
  rw [show (fun g => (R (x g)).val) = (fun g => U (x g).val) from
    funext fun g => same (x g) (kill g)]
  exact preserves A φ hc i (hU φ hc) (x := fun g => (x g).val) hx

end QACorner.Kummer
#print axioms QACorner.Kummer.preserves
#print axioms QACorner.Kummer.effective
