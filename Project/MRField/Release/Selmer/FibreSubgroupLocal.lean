import MRField.Release.Selmer.FibreSubgroup

/-!
# Tests for the local H⁰ and H¹ comparisons

These tests apply to all three forms of the positive subcomplex over a
commutative coefficient ring. At a silent place with no invariants,
the comparison holds and the local condition is vanishing in H¹.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.FibreSubgroup
open Filter Primitive Bar Boundary ContinuousFibre

variable {S V G : Type*} [CommRing S] [AddCommGroup V] [Module S V] [Group G]
  {L : G →* Module.End S V} {N : G → Filter G}

namespace AtPlace

/-- The two comparison tests reduce to a single preimage equality. -/
theorem iff_comap (P : Positive L N) :
    AtPlace P ↔ P.u1.comap (principal L) = P.u0 := by
  constructor
  · intro h
    exact le_antisymm (fun x hx => h.primitive x hx) (fun x hx => P.low x hx)
  · intro h
    exact of_primitive (fun w hw => (show w ∈ P.u1.comap (principal L) from hw) |> h.le)

/-- For the ordinary condition it suffices that the quotient have no
invariants. The fixed-vector test is stated in the original module. -/
theorem ordinary (mul : MulCont N) (act : LC₁ N L) (U : Submodule S V)
    (stable : ∀ g x, x ∈ U → L g x ∈ U)
    (fixed : ∀ x, (∀ g, L g x - x ∈ U) → x ∈ U) :
    AtPlace (Positive.ordinary mul act U stable) := by
  apply of_primitive
  intro w hw
  exact fixed w (show d0 L w ∈ values1 U N from hw).2

/-- For a two-term positive complex, test fixed vectors and relations
among its degree-one generators modulo principal cochains. -/
theorem short {U W : Type*} [AddCommGroup U] [Module S U] [AddCommGroup W] [Module S W]
    (a : U →ₗ[S] V) (b : W →ₗ[S] (G → V)) (δ : U →ₗ[S] W)
    (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L (a x) = b (δ x))
    (closed : ∀ y, d1 L (b y) = 0)
    (fixed : ∀ x, (∀ g, L g x = x) → ∃ u, a u = x)
    (relations : ∀ y x, d0 L x = b y → ∃ u, δ u = y) :
    AtPlace (Positive.short a b δ lc chain closed) := by
  apply of_primitive
  rintro w ⟨y,hy⟩
  obtain ⟨u,rfl⟩ := relations y w hy.symm
  have e : principal L (w - a u) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact hy.symm.trans (chain u).symm
  obtain ⟨z,hz⟩ := fixed _ (fun g => sub_eq_zero.mp (congrFun e g))
  exact ⟨z+u,by rw [map_add,hz,sub_add_cancel]⟩

theorem silent (fixed : ∀ x, (∀ g, L g x = x) → x = 0) :
    AtPlace (Positive.silent L N) := by
  apply of_primitive
  intro w hw
  have h : d0 L w = 0 := (Submodule.mem_bot S).mp hw
  exact (Submodule.mem_bot S).mpr (fixed w (fun g => sub_eq_zero.mp (congrFun h g)))

end AtPlace

/-- A zero positive complex imposes exactly the zero local class,
independently of any comparison hypotheses. -/
theorem silent_image (L : G →* Module.End S V) (N : G → Filter G) :
    LinearMap.range (positiveMap (Positive.silent L N)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨x,rfl⟩ := (boundaries L N).mkQ_surjective z
  obtain ⟨a,ha,w,hw⟩ := (mem_positiveImage _ _).mp hz
  have h : a.val = 0 := (Submodule.mem_bot S).mp ha
  rw [h,sub_zero] at hw
  exact (Submodule.mem_bot S).mpr ((class_zero x).mpr ⟨w,hw⟩)

end Selmer.FibreSubgroup

#print axioms Selmer.FibreSubgroup.AtPlace.iff_comap
#print axioms Selmer.FibreSubgroup.AtPlace.ordinary
#print axioms Selmer.FibreSubgroup.AtPlace.short
#print axioms Selmer.FibreSubgroup.AtPlace.silent
#print axioms Selmer.FibreSubgroup.silent_image
