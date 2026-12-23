import MRField.Release.QAInterpClearedFaces

/-! The finite level witness is already primitive after an arbitrary
coboundary adjustment. In particular the shifted representatives in
the full trace cannot have all their values in the second power of π. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power SAV
open scoped Classical
variable {k : Type} [Field k] (A : AbVar k)
    {p t m l M n b : ℕ} [hp : Fact p.Prime]
    {φ : GK k →* Indices p t} {hc : IsLocallyConstant φ}
    (P : PointTower A p t φ hc)

local notation "π" => Coeff.pi p t

theorem trace_power (x : Trace A p t) (n b : ℕ) :
    (π^b • x).val n = (delta p t (Geom A) ^ b) (x.val n) := by
  change π^b • x.val n = _
  induction b with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ b ih =>
    rw [pow_succ' π,pow_succ' (delta p t (Geom A)),mul_smul,end_mul,ih,pi_smul]

theorem kummer_adjusted (full : P.Full) (lt : b < n) (c : Trace A p t) :
    ∃ g, π^b • kummer A P g - scalar p t (φ g)⁻¹ • actionOn A p t g c + c ∉
      multiples π n (Trace A p t) := by
  by_contra! all
  have ht : IsOfFinAddOrder (c.val n) :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p^n,pow_pos hp.out.pos _,trace_killed c n⟩
  apply full n b lt (c.val n) ht
  funext g
  have hz := (value_zero _ n).mpr (all g)
  change (π^b • kummer A P g).val n -
    scalar p t (φ g)⁻¹ • untwisted (pointAction A k) p t g (c.val n) + c.val n = 0 at hz
  rw [trace_power,scalar_smul] at hz
  change (delta p t (Geom A) ^ b) ((kummer A P g).val n) =
    shift (LastStep p t) (Geom A) (φ g)⁻¹ (untwisted (pointAction A k) p t g (c.val n)) - c.val n
  exact sub_eq_zero.mp (by rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact hz)

variable [NumberField k] (F : Grid k p m t l M) (u v : Fin l → Fin M) (side : Bool)

theorem shifted_primitive (c : Trace A p t) (S : Finset (Fin l))
    (hit : atLayer A p t (m+1) (F.χ (vertex u v S))) :
    ∃ g, shifted F u v (actSign p t side) (actionOn A p t) (values A F u v side) c S g ∉
      multiples π 2 (Trace A p t) := by
  obtain ⟨g,hg⟩ := kummer_adjusted A (witness A side _ hit).choose
    (witness A side _ hit).choose_spec (show 1 < 2 from by decide) c
  rw [pow_one] at hg
  refine ⟨g,?_⟩
  rw [shifted,values,point,dite_eq_left hit]
  exact hg

end QAInterp
#print axioms QAInterp.trace_power
#print axioms QAInterp.kummer_adjusted
#print axioms QAInterp.shifted_primitive
