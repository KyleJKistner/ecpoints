import MRField.Release.ScoutPlaces

/-!
# Inverse twists and linear duals

Inversion on indices lets the second argument carry the inverse
character. This changes the adjoint parameter back to the original one.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 5200
namespace MRScout.Reflect
open MRField Orbit MRScout.Normal
open scoped Classical
variable {C M : Type} [CommGroup C] [Fintype C] [AddCommGroup M]
  {H : Subgroup C}
local notation "S" => shift H M
local notation "U" => integral H M

def rev : AddMonoid.End (integral H M) where
  toFun x := ⟨fun i => x.val i⁻¹,by
    intro i
    have he := Equiv.sum_comp (Equiv.inv H) (fun h : H => x.val (h.val * i⁻¹))
    change ∑ h : H, x.val (h.val * i)⁻¹ = 0
    simpa only [Equiv.inv_apply,Subgroup.coe_inv,mul_inv] using he.trans (x.property i⁻¹)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem twice (x : U) : rev (rev x) = x :=
  Subtype.ext (funext fun i => congrArg x.val (inv_inv i))

theorem moved (t : C) (x : U) : rev (S t x) = S t⁻¹ (rev x) := by
  apply Subtype.ext
  funext i
  change x.val (t * i⁻¹) = x.val (t⁻¹ * i)⁻¹
  rw [mul_inv,inv_inv]

variable {p a r : ℕ} [hp : Fact p.Prime]
local notation "V" => Points p a M
local notation "D" => delta p a M
local notation "E" => Adjoint.star p a M

theorem delta_rev (x : V) : rev (D x) = E (rev x) := by
  change rev (root p a M x - x) = _
  rw [map_sub]
  exact congrArg (· - rev x) (moved (generator (p^(a+1))) x)

theorem killed (x : V) (hx : (D ^ r) x = 0) : (D ^ r) (rev x) = 0 := by
  apply Adjoint.kernel (generator (p^(a+1)))
  change (E ^ r) (rev x) = 0
  exact (LiftGap.powers delta_rev r x).symm.trans ((congrArg rev hx).trans (map_zero _))

variable {G : Type} [Group G] [TopologicalSpace G]
  (ρ : DiscreteAction G M) (φ : G →* C) (hc : IsLocallyConstant φ)

omit [Fintype C] in
include hc in
theorem locally : IsLocallyConstant (φ⁻¹ : G →* C) := hc.comp (·⁻¹)

theorem action (g : G) (x : U) :
    rev ((twist H ρ φ⁻¹ (locally φ hc)).act g x) =
      (twist H ρ φ hc).act g (rev x) := by
  apply Subtype.ext
  funext i
  change ρ.act g (x.val ((φ g)⁻¹⁻¹ * i⁻¹)) = ρ.act g (x.val ((φ g)⁻¹ * i)⁻¹)
  rw [mul_inv]

theorem boundary (g : G) (x : U) :
    rev ((twist H ρ φ⁻¹ (locally φ hc)).boundary x g) =
      (twist H ρ φ hc).boundary (rev x) g := by
  rw [DiscreteAction.boundary,DiscreteAction.boundary,map_sub,action]

end MRScout.Reflect
#print axioms MRScout.Reflect.killed
#print axioms MRScout.Reflect.boundary
