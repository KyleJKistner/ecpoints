import MRField.Release.QAInterpAlternative

/-! The local point test has the rotation required for the active option.
The commutator is treated using good inertia on the embedded trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6800
namespace QAInterp
open MRField MRField.Orbit SAV Finset MRChecks.Power
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t : ℕ} [hp : Fact p.Prime]
    {P G : Type} [AddCommGroup P] [Module (Coeff.O p t) P]
    (f : P →ₗ[Coeff.O p t] Trace A p t) (inj : Function.Injective f)
    (φ : GK k →* Indices p t)
local notation "π" => Coeff.pi p t

omit [NumberField k] in
include inj in
theorem point_zero (τ : G → GK k) {x : G → P} (hx : x ∈ localPoint f τ φ)
    (g : G) (quiet : Quiet A p (τ g)) (one : φ (τ g) = 1) : x g = 0 := by
  apply inj
  rw [map_zero]
  apply tower_ext
  intro n i
  obtain ⟨z,hz⟩ := hx n
  have e := hz g
  rw [one,inv_one,map_one,one_smul] at e
  have hn := trace_killed (f (x g)) n
  rw [e] at hn ⊢
  exact sub_eq_zero.mpr (quiet (z.val i) n (congrFun (congrArg Subtype.val hn) i))

def rotationUnit (p t : ℕ) [Fact p.Prime] (side : Bool) : (Coeff.O p t)ˣ :=
  ⟨digit (actSign p t side (generator (p^(t+1)))),multiplier p t side,
    digit_multiplier _ _ _,(mul_comm _ _).trans (digit_multiplier _ _ _)⟩

variable [Group G] (τ : G →* GK k) (a : G)

def pointRotation (side : Bool) (ρ : GK k →* Module.End (Coeff.O p t) P) (inj : Function.Injective f)
    (equiv : ∀ g x, f (ρ g x) = actionOn A p t g (f x))
    (triv : ∀ g x, ρ (τ g) x - x ∈ multiples (Coeff.pi p t) 1 P)
    (spin : (φ (τ a))⁻¹ = actSign p t side (generator (p^(t+1))))
    (quiet : Quiet A p (τ a)) (comm : ∀ g, Quiet A p (τ ((a*g)⁻¹*(g*a)))) :
    QACorner.Rotation π a (localPoint f τ φ) where
  act g := scalar p t (φ (τ g))⁻¹ • ρ (τ g)
  d := rotationUnit p t side
  inertia x := by
    have eq : ρ (τ a) x = x := inj ((equiv _ _).trans (quiet_rep A _ quiet _))
    rw [LinearMap.smul_apply,eq,spin,← digit_eq,add_smul,one_smul,mul_smul,add_sub_cancel_left]
    rfl
  split g x := by
    obtain ⟨w,hw⟩ := twist_trivial (ρ (τ g)) (digit (φ (τ g))⁻¹) (triv g) x
    rw [pow_one,digit_eq] at hw
    exact ⟨w,hw⟩
  crossed x hx g h := by
    apply inj
    rw [map_add,LinearMap.smul_apply,map_smul,equiv]
    exact localPoint_cross f φ τ hx g h
  quiet x hx g := by
    apply point_zero f inj φ τ hx _ (comm g)
    rw [map_mul,map_inv,map_mul,map_mul,map_mul,map_inv,map_mul,map_mul,
      mul_comm (φ (τ a)),inv_mul_cancel]

end QAInterp
#print axioms QAInterp.point_zero
#print axioms QAInterp.rotationUnit
#print axioms QAInterp.pointRotation
