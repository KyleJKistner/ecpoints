import Selmer.GoodPlaceLang
import Selmer.WildKummer

/-!
# Good reduction and the Frobenius difference on divisible torsion

The geometric input is reduction of points compatible with the isogeny
and a Frobenius lift. Inertia acts trivially on reductions. We use only
one isogeny on the formal kernel, where it is bijective. The coefficient
ring acts on D but need not act on the geometric points.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.GoodPlace
open KummerPreimage Primitive Filter

variable {G A B R D : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]
    [CommRing R] [AddCommGroup D] [Module R D]
    {N : G → Filter G} {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
    {E : Embedding J M} {π : R}

/-- Smooth reduction and the prime-to-residue-characteristic formal
group property. Only surjectivity onto the first special-fibre kernel
is used from smooth reduction. -/
structure Reduction (F : Wild.Division π N E) (I : Subgroup G) (B : Type*) [AddCommGroup B]
    extends Fibre B where
  red : A →+ B
  frLift : G
  unram : ∀ u ∈ I, ∀ a, red (M u a) = red a
  action : ∀ a, red (M frLift a) = fr (red a)
  compat : ∀ a, red (F.φ a) = σ (red a)
  lift : ∀ b, σ b = 0 → ∃ a, red a = b
  formal_inj : ∀ a, red a = 0 → F.φ a = 0 → a = 0
  formal_surj : ∀ a, red a = 0 → ∃ y, red y = 0 ∧ F.φ y = a

namespace Reduction
variable {F : Wild.Division π N E} {I : Subgroup G} (C : Reduction F I B)

def torsion : D →+ B := C.red.comp E.i

theorem scalar (x : D) : C.torsion (π • x) = C.σ (C.torsion x) := by
  change C.red (E.i (π • x)) = _
  rw [← F.scalar,C.compat]
  rfl

theorem power (n : ℕ) (x : D) : C.torsion (π ^ n • x) = (C.σ ^ n) (C.torsion x) := by
  induction n with
  | zero => rw [pow_zero,one_smul,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',mul_smul,C.scalar,ih,pow_succ']
    rfl

theorem injective : Function.Injective C.torsion := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,hn⟩ := F.primary x
  induction n generalizing x with
  | zero => rwa [pow_zero,one_smul] at hn
  | succ n ih =>
    rw [pow_succ,mul_smul] at hn
    have z := ih (π • x) (by rw [C.scalar,hx,map_zero]) hn
    apply E.injective
    rw [map_zero]
    exact C.formal_inj _ hx (by rw [F.scalar,z,map_zero])

theorem lift_first (b : B) (hb : C.σ b = 0) : ∃ x, C.torsion x = b := by
  obtain ⟨a,ha⟩ := C.lift b hb
  obtain ⟨y,hy,hφ⟩ := C.formal_surj (F.φ a) (by rw [C.compat,ha,hb])
  obtain ⟨x,hx⟩ := F.kernel (a-y) (by rw [map_sub,hφ,sub_self])
  exact ⟨x,by change C.red (E.i x) = _; rw [hx,map_sub,hy,sub_zero,ha]⟩

theorem lift_primary (divide : ∀ x : D, ∃ y, π • y = x)
    (n : ℕ) (b : B) (hb : (C.σ ^ n) b = 0) : ∃ x, C.torsion x = b := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at hb
    exact ⟨0,(map_zero _).trans hb.symm⟩
  | succ n ih =>
    rw [pow_succ] at hb
    obtain ⟨x,hx⟩ := ih (C.σ b) hb
    obtain ⟨y,hy⟩ := divide x
    obtain ⟨z,hz⟩ := C.lift_first (b - C.torsion y)
      (by rw [map_sub,← C.scalar,hy,hx,sub_self])
    exact ⟨z+y,by rw [map_add,hz,sub_add_cancel]⟩

include C in
theorem inertia (u : G) (hu : u ∈ I) (x : D) : J u x = x := by
  apply C.injective
  change C.red (E.i (J u x)) = C.red (E.i x)
  rw [E.act,C.unram u hu]

/-- Lang on the entire special fibre and finiteness of its rational
points imply surjectivity of Fr - 1 on the primary coefficient group. -/
theorem lang_torsion (divide : ∀ x : D, ∃ y, π • y = x)
    (x : D) : ∃ y, J C.frLift y - y = x := by
  obtain ⟨n,hn⟩ := F.primary x
  have kill : (C.σ ^ n) (C.torsion x) = 0 := by rw [← C.power,hn,map_zero]
  obtain ⟨b,hb,m,hm⟩ := C.toFibre.primary_lang _ kill
  obtain ⟨y,rfl⟩ := C.lift_primary divide m b hm
  refine ⟨y,C.injective ?_⟩
  rw [map_sub]
  change C.red (E.i (J C.frLift y)) - _ = _
  rw [E.act,C.action]
  exact hb

include C in
/-- A geometric Kummer cocycle already vanishes on inertia before
taking the cohomology class. -/
theorem geometric_unramified {b : G → D} (h : Principal M (E.i ∘ b)) :
    ∀ u ∈ I, b u = 0 := by
  obtain ⟨y,hy⟩ := h
  intro u hu
  have e : M u y - y = E.i (b u) := congrFun hy u
  apply C.injective
  rw [map_zero]
  change C.red (E.i (b u)) = 0
  rw [← e,map_sub,C.unram u hu,sub_self]

end Reduction
end Selmer.GoodPlace

#print axioms Selmer.GoodPlace.Reduction.injective
#print axioms Selmer.GoodPlace.Reduction.lift_primary
#print axioms Selmer.GoodPlace.Reduction.inertia
#print axioms Selmer.GoodPlace.Reduction.lang_torsion
#print axioms Selmer.GoodPlace.Reduction.geometric_unramified
