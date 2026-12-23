import MRField.Release.Selmer.ContinuousTailReduction

/-!
# From the field restriction on H² to exactness of the continuous tail

The arithmetic input is surjectivity of the ordinary restriction
map on H² with residue-field coefficients. Its codomain includes
all local H², with no Selmer condition. We lift cochains after
choosing representatives in the field complex, and use the zero
positive component throughout this step.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousTail
open Filter Primitive Boundary ContinuousFibre ResidualSplitting Extension

variable {E V k W G S : Type*} [CommRing E] [AddCommGroup V] [Module E V]
    [Field k] [AddCommGroup W] [Module k W] [Group G]
    {A : Sites G S} {L : G →* Module.End E V} {L₀ : G →* Module.End k W}
    {N : G → Filter G} {O : ∀ v, A.D v → Filter (A.D v)}
    {F : Diagram A L N O} (F₀ : Diagram A L₀ N O)

abbrev H2 := ordinary (globalD F₀ 1) (globalD F₀ 2)
abbrev LocalH2 (v : S) := ordinary (localD F₀ v 1) (localD F₀ v 2)

theorem res_comm (v : S) (n : ℕ) (x : Co k W N n) :
    res F₀ v (n+1) (globalD F₀ n x) = localD F₀ v n (res F₀ v n x) :=
  pull_d L₀ _ (F₀.loc v) F₀.mul (F₀.local_mul v) F₀.act (F₀.action v) _ _

namespace Cohomology

variable {J X Y Z : Type*} [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    {P Q D : J → Type*} [∀ j, AddCommGroup (P j)] [∀ j, Module k (P j)]
    [∀ j, AddCommGroup (Q j)] [∀ j, Module k (Q j)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)]
    (a : X →ₗ[k] Y) (b : Y →ₗ[k] Z)
    (u : ∀ j, P j →ₗ[k] Q j) (v : ∀ j, Q j →ₗ[k] D j)
    (r : ∀ j, X →ₗ[k] P j) (s : ∀ j, Y →ₗ[k] Q j) (t : ∀ j, Z →ₗ[k] D j)
    (comm₁ : ∀ j x, s j (a x) = u j (r j x))
    (comm₂ : ∀ j y, t j (b y) = v j (s j y))

def onCycles (j : J) : LinearMap.ker b →ₗ[k] LinearMap.ker (v j) :=
  ((s j) ∘ₗ (LinearMap.ker b).subtype).codRestrict _ (by
    intro x
    change v j (s j x.val) = 0
    rw [← comm₂,LinearMap.mem_ker.mp x.property,map_zero])

def restriction : ordinary a b →ₗ[k] (∀ j, ordinary (u j) (v j)) :=
  LinearMap.pi fun j =>
    (image a b).liftQ ((image (u j) (v j)).mkQ ∘ₗ onCycles b v s t comm₂ j) (by
      intro x hx
      obtain ⟨y,hy⟩ := (show ∃ y, a y = x.val from hx)
      apply LinearMap.mem_ker.mpr
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨r j y,?_⟩
      change u j (r j y) = s j x.val
      rw [← comm₁,hy])

theorem representatives
    (pt : Function.Surjective (restriction a b u v r s t comm₁ comm₂))
    (w : ∀ j, Q j) (hw : ∀ j, v j (w j) = 0) :
    ∃ (y : Y) (c : ∀ j, P j), b y = 0 ∧ ∀ j, s j y - u j (c j) = w j := by
  let z (j : J) : LinearMap.ker (v j) := ⟨w j,hw j⟩
  obtain ⟨x,hx⟩ := pt (fun j => (image (u j) (v j)).mkQ (z j))
  obtain ⟨y,rfl⟩ := (image a b).mkQ_surjective x
  have loc (j : J) : ∃ d, u j d = s j y.val - w j := by
    let B := image (u j) (v j)
    have e : B.mkQ (onCycles b v s t comm₂ j y) = B.mkQ (z j) := congrFun hx j
    rw [Submodule.mkQ_apply,Submodule.mkQ_apply,Submodule.Quotient.eq] at e
    exact e
  choose c hc using loc
  exact ⟨y.val,c,y.property,fun j => by rw [hc,sub_sub_cancel]⟩

end Cohomology

/-- Ordinary global-to-local restriction on field cohomology. -/
def restrictionH2 : H2 F₀ →ₗ[k] (∀ v, LocalH2 F₀ v) :=
  Cohomology.restriction (globalD F₀ 1) (globalD F₀ 2) (fun v => localD F₀ v 1)
    (fun v => localD F₀ v 2) (fun v => res F₀ v 1) (fun v => res F₀ v 2)
    (fun v => res F₀ v 3) (fun v => res_comm F₀ v 1) (fun v => res_comm F₀ v 2)

/-- Convert surjectivity on quotient spaces to a representative and
local one-cochains correcting its restrictions. -/
theorem representatives (pt : Function.Surjective (restrictionH2 F₀))
    (w : ∀ v, Co k W (O v) 2) (hw : ∀ v, localD F₀ v 2 (w v) = 0) :
    ∃ (a : Co k W N 2) (c : ∀ v, Co k W (O v) 1),
      globalD F₀ 2 a = 0 ∧ ∀ v, res F₀ v 2 a - localD F₀ v 1 (c v) = w v :=
  Cohomology.representatives (globalD F₀ 1) (globalD F₀ 2) (fun v => localD F₀ v 1)
    (fun v => localD F₀ v 2) (fun v => res F₀ v 1) (fun v => res F₀ v 2)
    (fun v => res F₀ v 3) (fun v => res_comm F₀ v 1) (fun v => res_comm F₀ v 2) pt w hw

namespace Extension

variable (T : Extension F) {p : V →+ W} {m : Ideal E}
    (surj : Function.Surjective p)
    (ker : ∀ x, p x = 0 ↔ x ∈ multiples m V)
    (act : ∀ g x, p (L g x) = L₀ g (p x))

include surj ker act in
theorem onto_of_pt [Finite E] (pt : Function.Surjective (restrictionH2 F₀)) :
    T.Onto m 1 := by
  intro w hw
  let w₀ (v : S) := reduce (k := k) p (O v) 2 (w v)
  have localAct (v : S) (g : A.D v) (x : V) :
      p ((L.comp (A.loc v)) g x) = (L₀.comp (A.loc v)) g (p x) := act _ x
  have closed (v : S) : localD F₀ v 2 (w₀ v) = 0 := by
    have h := (reduce_zero (k := k) ker 3 _).mpr (hw v)
    rw [reduce_d (localAct v) (F.local_mul v) (F.action v) (F₀.action v)] at h
    exact h
  obtain ⟨a₀,c₀,ha₀,hc₀⟩ := representatives F₀ pt w₀ closed
  obtain ⟨a,rfl⟩ := reduce_onto (E := E) (k := k) surj N 2 a₀
  choose c hc using fun v => reduce_onto (E := E) (k := k) surj (O v) 1 (c₀ v)
  refine ⟨a,0,c,?_,?_,?_⟩
  · apply (reduce_zero (k := k) ker 3 _).mp
    rw [reduce_d act F.mul F.act F₀.act]
    exact ha₀
  · intro v
    rw [Pi.zero_apply,map_zero]
    exact Submodule.zero_mem _
  · intro v
    apply (reduce_zero (k := k) ker 2 _).mp
    rw [Pi.zero_apply,map_zero,sub_zero,map_sub,map_sub,
      reduce_d (localAct v) (F.local_mul v) (F.action v) (F₀.action v),hc,sub_eq_zero]
    exact (hc₀ v).symm

end Extension

end Selmer.ContinuousTail

#print axioms Selmer.ContinuousTail.restrictionH2
#print axioms Selmer.ContinuousTail.representatives
#print axioms Selmer.ContinuousTail.Extension.onto_of_pt
