import MRField.Discrete
import MRField.Traceless

/-!
# The cyclic twist as a discrete Galois module

Translation in the argument supplies the cyclotomic scalar action.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

def pointAction {k : Type} [Field k] (A : AbVar k) (K : Type) [Field K] [Algebra k K] :
    DiscreteAction (GK K) (A.Point (AlgebraicClosure K)) where
  act := ⟨⟨A.act, AddMonoidHom.ext A.act_one⟩,fun g t => AddMonoidHom.ext (A.act_mul g t)⟩
  lc := A.continuous_action

namespace Orbit
open Filter
open scoped Topology
variable {C G M N : Type} [CommGroup C] [Fintype C]
  [Group G] [TopologicalSpace G] [AddCommGroup M] [AddCommGroup N] (H : Subgroup C)

def map (f : M →+ N) : integral H M →+ integral H N where
  toFun F := ⟨fun i => f (F.val i),fun i => by
    simp only [trace,← map_sum]
    exact (congrArg f (F.property i)).trans (map_zero f)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero f)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add f _ _)

def shift (M : Type) [AddCommGroup M] : C →* AddMonoid.End (integral H M) where
  toFun t :=
    { toFun F := ⟨fun i => F.val (t * i),fun i => by
        have e := F.property (t * i)
        simpa only [trace,mul_left_comm t] using e⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_one' := AddMonoidHom.ext fun F =>
    Subtype.ext (funext fun i => congrArg F.val (one_mul i))
  map_mul' s t := AddMonoidHom.ext fun F => Subtype.ext (funext fun i =>
    congrArg F.val (by rw [mul_comm s t,mul_assoc]))

theorem shift_apply (t : C) (F : integral H M) (i : C) :
    (shift H M t F).val i = F.val (t * i) := rfl

variable (ρ : DiscreteAction G M) (φ : G →* C) (hc : IsLocallyConstant φ)

def twisted : G →* AddMonoid.End (integral H M) where
  toFun g := (map H (ρ.act g)).comp (shift H M (φ g)⁻¹)
  map_one' := by
    rw [map_one,map_one,inv_one,map_one]
    rfl
  map_mul' g t := by
    apply AddMonoidHom.ext
    intro F
    apply Subtype.ext
    funext i
    change ρ.act (g*t) (F.val ((φ (g*t))⁻¹ * i)) =
      ρ.act g (ρ.act t (F.val ((φ t)⁻¹ * ((φ g)⁻¹ * i))))
    rw [map_mul,map_mul,mul_inv_rev,mul_assoc]
    rfl

def twist (hc : IsLocallyConstant φ) : DiscreteAction G (integral H M) where
  act := twisted H ρ φ
  lc F := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have hs : ∀ᶠ t in 𝓝 g, ∀ i : C, ρ.act t (F.val i) = ρ.act g (F.val i) :=
      eventually_all.mpr fun i => (IsLocallyConstant.iff_eventually_eq _).mp (ρ.lc _) g
    filter_upwards [hs,(IsLocallyConstant.iff_eventually_eq _).mp hc g] with t ht he
    apply Subtype.ext
    funext i
    change ρ.act t (F.val ((φ t)⁻¹ * i)) = ρ.act g (F.val ((φ g)⁻¹ * i))
    rw [he,ht]

theorem twist_apply (hc : IsLocallyConstant φ) (g : G) (F : integral H M) (i : C) :
    ((twist H ρ φ hc).act g F).val i = ρ.act g (F.val ((φ g)⁻¹ * i)) := rfl

theorem shift_stable (hc : IsLocallyConstant φ) (t : C) :
    (twist H ρ φ hc).stable (shift H M t) := by
  intro g
  apply AddMonoidHom.ext
  intro F
  apply Subtype.ext
  funext i
  change ρ.act g (F.val (t * ((φ g)⁻¹ * i))) =
    ρ.act g (F.val ((φ g)⁻¹ * (t * i)))
  rw [mul_left_comm]

theorem twist_fixed (hc : IsLocallyConstant φ) (F : integral H M) :
    F ∈ (twist H ρ φ hc).fixed ↔ ∀ g i, ρ.act g (F.val i) = F.val (φ g * i) := by
  constructor
  · intro hf g i
    have h := congrFun (congrArg Subtype.val (hf g)) (φ g * i)
    simpa only [twist_apply,inv_mul_cancel_left] using h
  intro hf g
  apply Subtype.ext
  funext i
  rw [twist_apply,hf,mul_inv_cancel_left]

end Orbit
end MRField
#print axioms MRField.Orbit.twist_fixed
