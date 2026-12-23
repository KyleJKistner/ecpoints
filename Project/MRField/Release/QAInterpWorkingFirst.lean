import MRField.Release.QAInterpWorkingValue
import MRField.Release.QAInterpIntrinsicList

/-! Reduction of common local conditions on a stable sublattice to its
own first-level crossed homomorphisms. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8400
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit SAV MRChecks.Power
open scoped Classical
variable {p t : ℕ} [hp : Fact p.Prime]
local notation "π" => Coeff.pi p t

section
variable {U M : Type} [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup M] {D : AddMonoid.End M} (q : QACorner.Readings (Coeff.pi p t) U D)

theorem read_scalar_first (s : Indices p t) (u : U) : q.value 1 (scalar p t s • u) = q.value 1 u := by
  apply (q.congr _ _ _).mpr
  rw [← digit_eq,add_smul,one_smul,add_sub_cancel_left,mul_smul]
  exact ⟨_,by rw [pow_one]⟩

theorem read_killed (u : U) : p • q.value 1 u = 0 := by
  rw [← map_nsmul,LatticeDigits.zero_read]
  obtain ⟨a,ha⟩ := Coeff.ramified p t
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Coeff.e_pos p t).ne'
  rw [← Nat.cast_smul_eq_nsmul (Coeff.O p t),← ha,hn,pow_succ' π,mul_smul,mul_smul]
  exact ⟨_,by rw [pow_one]⟩

end

namespace Working
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {P : QADuality.Piece A p t} (L : Working P)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
    {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p t)
    (I : Set (GK k))

theorem first_action (g : GK k) (x : L.space) :
    L.digits.value 1 (L.rep g x) = (L.action φ hc).act g (L.digits.value 1 x) :=
  (read_scalar_first L.digits (φ g)⁻¹ (L.rep g x)).symm.trans (L.at_twist φ hc g 1 x)

theorem first_fixed {g : GK k} (good : Quiet A p g) (x : L.space) :
    (L.action φ hc).act g (L.digits.value 1 x) = L.digits.value 1 x := by
  have h : L.rep g x = x := Subtype.ext (Subtype.ext (quiet_rep A g good x.val.val))
  exact (L.first_action φ hc g x).symm.trans (congrArg _ h)

theorem tests_sat : sat π (L.tests places ψ) ≤ L.tests places ψ := by
  rintro x ⟨m,hm⟩
  exact conditions_sat A places ψ (x := fun g => L.embed (x g)) ⟨m,hm⟩

theorem tests_lc (x : GK k → L.space) (hx : x ∈ L.tests places ψ) (n : ℕ) :
    IsLocallyConstant (L.digits.value n ∘ x) := by
  have h : (fun g => L.embed (x g)) ∈ conditions A places ψ := hx
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (h (n+L.loss)).1 g] with a ha
  exact congrArg L.index.proj (show P.component (n+L.loss) (x a).val =
    P.component (n+L.loss) (x g).val from Subtype.ext (Subtype.ext ha))

abbrev pool := residual π L.rep (L.tests places ψ) I

theorem lift_first {z : GK k → Dig π 1 (↥L.space)} (hz : z ∈ L.pool places ψ I) :
    ∃ x ∈ L.tests places ψ, reduce π x = z ∧
      (L.action φ hc).crossed (L.digits.value 1 ∘ x) ∧
      ∀ g ∈ I, L.digits.value 1 (x g) = 0 :=
  LatticeDigits.lift_first L.digits (L.action φ hc) L.rep (L.tests places ψ) I
    (L.first_action φ hc) (L.tests_sat places ψ)
    (fun x hx => L.tests_lc places ψ x hx 1) hz

end Working
end QAInterp
#print axioms QAInterp.read_scalar_first
#print axioms QAInterp.read_killed
#print axioms QAInterp.Working.first_action
#print axioms QAInterp.Working.first_fixed
#print axioms QAInterp.Working.tests_sat
#print axioms QAInterp.Working.tests_lc
#print axioms QAInterp.Working.lift_first
