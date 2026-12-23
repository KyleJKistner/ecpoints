import MRField.Release.ScoutDigitForm
import MRField.Release.ScoutMulBar

/-!
# Tate actions, multiplicative signs and continuity of the scalar cup

These are the identifications needed to pass the cochain identity to
the absolute arithmetic complex without a second local class map.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
namespace MRScout.Digit
open MRField MRChecks.Cochains Function Filter Topology
variable {G U : Type} [Group G] [CommGroup U] {n : ℕ}

abbrev units (σ : G →* MulAut U) : DistribMulAction G (Additive U) where
  smul g u := Additive.ofMul (σ g u.toMul)
  one_smul u := by change Additive.ofMul (σ 1 u.toMul) = u; rw [map_one]; rfl
  mul_smul g t u := by change Additive.ofMul (σ (g*t) u.toMul) = _; rw [map_mul]; rfl
  smul_zero g := congrArg Additive.ofMul (map_one (σ g))
  smul_add g x y := congrArg Additive.ofMul (map_mul (σ g) x.toMul y.toMul)

abbrev scale (χ : G →* ZMod n) : DistribMulAction G (ZMod n) where
  smul g v := χ g * v
  one_smul v := by change χ 1 * v = v; rw [map_one,one_mul]
  mul_smul g t v := by change χ (g*t) * v = χ g * (χ t * v); rw [map_mul,mul_assoc]
  smul_zero g := mul_zero _
  smul_add g x y := mul_add _ _ _

theorem cycle (σ : G →* MulAut U) (z : G → G → Additive U) :
    letI := units σ
    (∀ g h k, d2 z g h k = 0) → MulBar.Cycle σ (fun g h => (z g h).toMul) := by
  let := units σ
  intro e g h k
  apply Additive.ofMul.injective
  change g • z h k + z g (h*k) = z (g*h) k + z g h
  have d := sub_eq_zero.mp (show g • z h k - z (g*h) k + z g (h*k) - z g h = 0 from e g h k)
  rw [← d]
  abel

theorem locally [TopologicalSpace G] {M N V : Type} [AddCommGroup N]
    (ρ : DiscreteAction G N) (B : M → N → V) {x : G → M} {y : G → N}
    (hx : IsLocallyConstant x) (hy : IsLocallyConstant y) :
    IsLocallyConstant (fun t : G × G => B (x t.1) (ρ.act t.1 (y t.2))) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
  rintro ⟨g,h⟩
  filter_upwards [(continuous_fst.tendsto (g,h)).eventually (hx.eventually_eq g),
    (continuous_snd.tendsto (g,h)).eventually (hy.eventually_eq h),
    (continuous_fst.tendsto (g,h)).eventually ((ρ.lc (y h)).eventually_eq g)]
    with t a c f
  change x t.1 = x g at a
  change y t.2 = y h at c
  change ρ.act t.1 (y h) = ρ.act g (y h) at f
  rw [c,a,f]

end MRScout.Digit
#print axioms MRScout.Digit.cycle
#print axioms MRScout.Digit.locally

