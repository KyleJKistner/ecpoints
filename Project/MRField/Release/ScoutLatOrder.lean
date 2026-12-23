import MRField.Release.ScoutLatAction
import MRField.Parameter

/-!
# Ramification descends along an equivariant quotient of additive groups

The cyclotomic relation descends along the surjection. Realizing the
coefficient ring afresh produces a commuting unit on the new module.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}
open MRField.Orbit

variable {p a : ℕ} [Fact p.Prime]

def poly (p a : ℕ) (D : AddMonoid.End M) : AddMonoid.End M :=
  ∑ i ∈ Finset.range p, ((D+1) ^ (p^a)) ^ i

theorem poly_map (p a : ℕ) (f : M →+ N) (hf : ∀ x, f (D x) = E (f x)) (x : M) :
    f (poly p a D x) = poly p a E (f x) := by
  have hr (z : M) : f ((D+1) z) = (E+1) (f z) :=
    (map_add f (D z) z).trans (congrArg (· + f z) (hf z))
  let ev : AddMonoid.End M →+ M := ⟨⟨fun A => A x,rfl⟩,fun _ _ => rfl⟩
  let ev' : AddMonoid.End N →+ N := ⟨⟨fun A => A (f x),rfl⟩,fun _ _ => rfl⟩
  change f (ev (poly p a D)) = ev' (poly p a E)
  rw [poly,poly,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_mul,← pow_mul]
  exact powers f hr _ x

theorem poly_trace : poly p a (Orbit.delta p a M) = 0 := by
  rw [poly,Orbit.delta,sub_add_cancel]
  exact Orbit.polynomial p a M

theorem of_poly (eq : poly p a E = 0) (h : α.stable E) : Ramified α E p (Coeff.e p a) := by
  let A := Coeff.realizes (p := p) (a := a) (E+1) eq
  have hs : α.stable (E+1) := fun g => (h g).add_right (Commute.one_right _)
  have hf : ∀ y, α.stable (A y) := fun y g => Coeff.commutes _ _ (hs g) y
  have ed : A (Coeff.pi p a) = E := (Coeff.realizes_pi _ _).trans (add_sub_cancel_right _ _)
  obtain ⟨u,hu⟩ := Coeff.ramified p a
  refine ⟨Coeff.e_pos _ _,h,Units.map A.toRingHom.toMonoidHom u,hf u.val,?_,?_⟩
  · rw [← ed]
    exact (Commute.all _ u.val).map A
  · change _ * A u.val = _
    rw [← ed,← map_pow,← map_mul,hu,map_natCast]

namespace Scale

omit [Fact p.Prime] in
theorem descends (f : Scale D E l) (hd : poly p a D = 0) : poly p a E = 0 := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := f.onto y
  change poly p a E (f.out x) = 0
  rw [← poly_map p a f.out f.forward,hd]
  exact map_zero _

theorem cyclotomic (f : Scale (Orbit.delta p a M) E l) : poly p a E = 0 :=
  f.descends poly_trace

theorem ramified (f : Scale (Orbit.delta p a M) E l) (h : α.stable E) :
    Ramified α E p (Coeff.e p a) := of_poly f.cyclotomic h


end Scale
end MRScout.Lattice
#print axioms MRScout.Lattice.Scale.cyclotomic
#print axioms MRScout.Lattice.Scale.ramified
