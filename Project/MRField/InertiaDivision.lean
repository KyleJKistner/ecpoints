import MRField.Residual

/-!
# Inertia on trace twists and division points

We use the good reduction criterion for the untwisted action only.
An inertia element fixing the multiple of a point fixes the point.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
namespace MRField.Orbit
open MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l n : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} {hc : IsLocallyConstant φ}
    {I : Subgroup G}

def InertiaGood (ρ : DiscreteAction G M) (I : Subgroup G) (p : ℕ) : Prop :=
  ∀ t ∈ I, ∀ (x : M) (n : ℕ), (p^n) • (ρ.act t x - x) = 0 → ρ.act t x = x

local notation "W" => twist (LastStep p a) ρ φ hc
local notation "R" => shift (LastStep p a) M
variable (good : InertiaGood ρ I p)
    {w : Points p a M} {t : G}
include good

omit [Fact p.Prime] in
theorem InertiaGood.torsion (ht : t ∈ I) (x : M) {n : ℕ} (hx : (p^n) • x = 0) :
    ρ.act t x = x := by
  apply good t ht x n
  rw [smul_sub,← map_nsmul,hx,map_zero,sub_zero]

theorem inertia_trivial (hw : ∀ g, (p^n) • ((W).boundary w g) = 0)
    (ht : t ∈ I) (he : φ t = 1) : (W).act t w = w := by
  apply Subtype.ext
  funext i
  rw [twist_apply,he,inv_one,one_mul]
  apply good t ht _ n
  have e := congrFun (congrArg Subtype.val (hw t)) i
  change (p^n) • (ρ.act t (w.val ((φ t)⁻¹ * i)) - w.val i) = 0 at e
  rwa [he,inv_one,one_mul] at e

theorem commute_at [hi : I.Normal] (hw : ∀ g, (p^n) • ((W).boundary w g) = 0)
    (ht : t ∈ I) (g : G) :
    (W).act g ((W).act t w) = (W).act t ((W).act g w) := by
  let k := (t*g)⁻¹ * (g*t)
  have hk : k ∈ I := by
    have hg := hi.conj_mem _ (I.inv_mem ht) g⁻¹
    rw [inv_inv] at hg
    unfold k
    rw [mul_inv_rev,← mul_assoc]
    exact I.mul_mem hg ht
  have he : φ k = 1 := by
    unfold k
    rw [map_mul,map_inv,map_mul,map_mul,mul_comm (φ t),inv_mul_cancel]
  have h : (W).act k w = w := inertia_trivial good hw hk he
  calc
    _ = (W).act (g*t) w := by rw [map_mul]; rfl
    _ = (W).act ((t*g)*k) w := by rw [show (t*g)*k = g*t from mul_inv_cancel_left _ _]
    _ = _ := by rw [map_mul,end_mul,h,map_mul]; rfl

omit good in
theorem remove_shift (t : G) (x : Points p a M) :
    R (φ t) ((W).act t x) = map (LastStep p a) (ρ.act t) x := by
  apply Subtype.ext
  funext i
  rw [shift_apply,twist_apply,inv_mul_cancel_left]
  rfl

theorem inertia_translate [I.Normal] (hw : ∀ g, (p^n) • ((W).boundary w g) = 0)
    (ht : t ∈ I) (g : G) :
    (W).boundary (R (φ t) ((W).act t w)) g = (W).boundary w g := by
  have comm (x : Points p a M) : (W).act g (R (φ t) x) = R (φ t) ((W).act g x) :=
    DFunLike.congr_fun (shift_stable _ _ _ hc (φ t) g).eq x
  rw [DiscreteAction.boundary,comm,commute_at good hw ht,← map_sub,← map_sub,remove_shift]
  apply Subtype.ext
  funext i
  exact InertiaGood.torsion good ht _ (n := n) (congrFun (congrArg Subtype.val (hw g)) i)

end MRField.Orbit
#print axioms MRField.Orbit.inertia_translate
