import Bridge.PowerNormal

/-!
# Primitive fixed points inherit the equivariant lattice

The ambient action may have nontrivial kernel. Rotation-equivariance
of the integral lattice suffices for the restriction argument.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 285000
set_option maxRecDepth 5100
namespace ECPoints.RelativeTwist
open Selmer KummerPreimage ECPoints.PadicChart
open scoped Fin.CommRing Classical
variable {p q N : ℕ} [NeZero N] [NeZero q] (h : N = q*p)
local notation "T" => Selmer.SwitchRing.Frame.Arithmetic.Tuples

namespace Normal
open Function

variable {A Z V G : Type} [AddCommGroup A] [AddCommGroup Z] [AddCommGroup V]
    [Group G] (a : G →* AddMonoid.End A) (χ : Additive G →+ Fin N)
    (U : G →* AddMonoid.End V) (e : V ≃+ Tuples (kernel h) A)
    (law : ∀ g x, e (U g x) = action (kernel h) a χ g (e x))

local notation "R" => rational (Twist.action a χ)

def toFixed : rational U →+ (R) := AddMonoidHom.mk'
  (fun x => ⟨ambient h (e x.val),fun g => by
    have eq := law g x.val
    rw [x.property] at eq
    apply Subtype.ext
    funext i
    rw [Twist.action_apply,ambient_val]
    exact (action_apply (kernel h) a χ g (e x.val) i).symm.trans
      (congrFun (congrArg Subtype.val eq.symm) i)⟩)
  (fun x y => Subtype.ext (by
    change ambient h (e (x.val+y.val)) = ambient h (e x.val) + ambient h (e y.val)
    rw [map_add,map_add]))

theorem toFixed_val (x : rational U) : (toFixed h a χ U e law x).val.val = (e x.val).val := rfl

theorem toFixed_injective : Injective (toFixed h a χ U e law) := by
  intro x y he
  exact Subtype.ext (e.injective (Subtype.ext
    (congrArg (fun z : R => z.val.val) he)))

theorem mem_toFixed (x : R) :
    x ∈ (toFixed h a χ U e law).range ↔ x.val.val ∈ normZero (kernel h) A := by
  constructor
  · rintro ⟨x,rfl⟩
    exact (e x.val).property
  · intro hx
    let z : Tuples (kernel h) A := ⟨x.val.val,hx⟩
    have hz : e.symm z ∈ rational U := by
      intro g
      apply e.injective
      rw [law,e.apply_symm_apply]
      apply Subtype.ext
      funext i
      rw [action_apply]
      exact (Twist.action_apply a χ g x.val i).symm.trans
        (congrFun (congrArg Subtype.val (x.property g)) i)
    refine ⟨⟨e.symm z,hz⟩,Subtype.ext (Subtype.ext ?_)⟩
    rw [toFixed_val]
    exact congrArg Subtype.val (e.apply_symm_apply z)


include law in
theorem fixed_lattice (j : (T) N Z →+ (R)) (inj : Injective j) (fin : j.range.FiniteIndex)
    (cycle : ∀ x, (j (SwitchRing.Frame.Arithmetic.rotate N Z x)).val =
      SwitchRing.Frame.Arithmetic.rotate N A (j x).val) :
    ∃ L : AddSubgroup (rational U), L.FiniteIndex ∧ Nonempty (L ≃+ Tuples (kernel h) Z) := by
  let f := (rational (Twist.action a χ)).subtype.comp j
  have hf : Injective f := Subtype.val_injective.comp inj
  refine pull (toFixed h a χ U e law) j (ambient h)
    (toFixed_injective h a χ U e law) inj (ambient_inj h) fin fun x => ?_
  rw [mem_toFixed]
  change (f x).val ∈ normZero (kernel h) A ↔ _
  rw [norm_iff h f hf cycle]
  exact ⟨fun hx => ⟨⟨x.val,hx⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩

end Normal
end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.Normal.fixed_lattice
