import MRField.Level
import MRField.Divide

/-!
# The first layer is exactly ordinary p-torsion

The identification below is equivariant, independent of the twist
and valid in all dimensions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

def killed (p : ℕ) (M : Type) [AddCommGroup M] : AddSubgroup M :=
  (nsmulAddMonoidHom (α := M) p).ker

namespace Orbit
variable (p a : ℕ) [hp : Fact p.Prime] {M G : Type} [AddCommGroup M]
  [Group G] [TopologicalSpace G]

theorem constant {F : Points p a M} (h : delta p a M F = 0) (i : Indices p a) :
    F.val i = F.val 1 := by
  have he : shift (LastStep p a) M (generator (p^(a+1))) F = F := sub_eq_zero.mp h
  have hall (j : ℕ) :
      shift (LastStep p a) M (generator (p^(a+1)) ^ j) F = F := by
    induction j with
    | zero => rw [pow_zero,map_one]; rfl
    | succ j ih => rw [pow_succ (generator (p^(a+1))) j,map_mul,end_mul,he,ih]
  obtain ⟨j,rfl⟩ := coordinates _ i
  simpa only [shift_apply,mul_one] using congrFun (congrArg Subtype.val (hall j)) 1

theorem const_trace (x : M) (i : Indices p a) :
    trace (LastStep p a) (fun _ => x) i = p • x := by
  rw [trace_gen _ (last_group p a),order_last,Finset.sum_const,Finset.card_range]

def residual (M : Type) [AddCommGroup M] :
    level (delta p a M) 1 ≃+ killed p M where
  toFun F := ⟨F.val.val 1,by
    have hf := (level.mem _ _).mp F.property
    rw [pow_one] at hf
    change p • F.val.val 1 = 0
    rw [← const_trace p a _ 1,show (fun _ : Indices p a => F.val.val 1) = F.val.val from
      funext fun i => (constant _ _ hf i).symm]
    exact F.val.property _⟩
  invFun x := ⟨⟨fun _ => x.val,fun i => (const_trace p a _ i).trans x.property⟩,by
    rw [level.mem,pow_one]
    apply sub_eq_zero.mpr
    rfl⟩
  left_inv F := by
    have hf := (level.mem _ _).mp F.property
    rw [pow_one] at hf
    exact Subtype.ext (Subtype.ext (funext fun i => (constant _ _ hf i).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem residual_action (ρ : DiscreteAction G M)
    (φ : G →* Indices p a) (hc : IsLocallyConstant φ) (g : G)
    (F : level (delta p a M) 1) :
    (residual p a M ((level.action 1 (ramified p a ρ φ hc).stable).act g F)).val =
      ρ.act g (residual p a M F).val := by
  have hf := (level.mem _ _).mp F.property
  rw [pow_one] at hf
  exact congrArg (ρ.act g) (constant _ _ hf ((φ g)⁻¹ * 1))

theorem delta_surj {k : Type} [Field k] [NumberField k] (A : AbVar k) :
    Function.Surjective (delta p a (Geom A)) :=
  (ramified p a (pointAction A k) 1 (by
    exact (IsLocallyConstant.const (1 : Indices p a)))).surj (divisible A _ hp.out.pos)

theorem cardinal {k : Type} [Field k] [NumberField k] (A : AbVar k) (n : ℕ) :
    Nat.card (level (delta p a (Geom A)) n) = Nat.card (killed p (Geom A)) ^ n := by
  rw [level.size _ _ (delta_surj _ _ _),← level.one,Nat.card_congr (residual p a (Geom A)).toEquiv]

theorem finite_level {k : Type} [Field k] [NumberField k] (A : AbVar k) (n : ℕ) :
    Finite (level (delta p a (Geom A)) n) := by
  have : Finite (killed p (Geom A)) := (PowAPI.finite A (AlgebraicClosure k) hp.out.pos).to_subtype
  exact Nat.finite_of_card_ne_zero (by rw [cardinal]; exact pow_ne_zero _ Nat.card_pos.ne')

end Orbit
end MRField
#print axioms MRField.Orbit.residual_action
#print axioms MRField.Orbit.finite_level
