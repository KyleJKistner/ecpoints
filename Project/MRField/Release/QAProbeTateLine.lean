import MRField.Release.QAProbeLocal
import MRField.Release.Bridge.ArithmeticKummer

/-! The genuine mod-p Tate action on the scalar coordinate. The
auxiliary field of the experiment already contains the required roots
of unity, so its entire Galois subgroup acts trivially. -/
noncomputable section
set_option autoImplicit false
namespace QAProbe
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open MRField.Auxiliary CFT NumberField ECPoints.Global
open scoped Classical

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
    {h : K ≤ L} {p n : ℕ} [NeZero n]

@[instance_reducible] def tateAction (K : IntermediateField ℚ ℂ) (p : ℕ) :
    DistribMulAction (GK K) (ZMod p) where
  smul g x := tateLine K p g * x
  one_smul x := by change tateLine K p 1 * x = x; rw [map_one,one_mul]
  mul_smul g r x := by
    change tateLine K p (g*r) * x = tateLine K p g * (tateLine K p r * x)
    rw [map_mul,mul_assoc]
  smul_zero g := mul_zero _
  smul_add g x y := mul_add _ _ _

theorem tate_fixed (s : Setup h n) (hp : p ∣ n) (g : GK K) (hg : g ∈ GKrel K L) :
    tateLine K p g = 1 := by
  have nz : NeZero p := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hp⟩
  apply injective_tateChar p
  change tateChar p (modCyc p g.val).val = tateRoot p
  rw [← gal_tateRoot]
  have e : g.val (inclQbar L s.ζ) = inclQbar L s.ζ :=
    apply_inclQbar L (⟨g.val,hg⟩ : GK L) _
  exact CFT.Kummer.fixed_pow_one (s.primitive.map_of_injective (inclQbar L).injective)
    g.val.toRingHom e (y := tateRoot p)
    (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (tateRoot_pow p)).trans hp))

theorem tate_incl (s : Setup h n) (hp : p ∣ n) (g : GK L) (x : ZMod p) :
    letI := tateAction K p
    incl h g • x = x := by
  change tateLine K p (incl h g) * x = x
  rw [tate_fixed s hp _ g.prop,one_mul]

end QAProbe
#print axioms QAProbe.tateAction
#print axioms QAProbe.tate_fixed
#print axioms QAProbe.tate_incl
