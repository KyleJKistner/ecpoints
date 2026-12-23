import MRField.Release.QAInterpTrivial

/-! A graph identity and a change of base pass through an integral
projection with the same scale on both sides. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace QAInterp
open MRChecks.Power
open scoped Classical
namespace Scaled

variable {R T V P : Type} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup V] [Module R V] [AddCommGroup P] [Module R P]
    {π : R} {d e n q h : ℕ} (f : T →ₗ[R] V) (inc : P →ₗ[R] V)
    (reg : regular π V) (inj : Function.Injective inc)

include reg inj in
theorem graph (a : Module.End R T) (b : Module.End R V) (c : Module.End R P)
    (af : ∀ x, f (a x) = b (f x)) (ci : ∀ x, inc (c x) = b (inc x))
    (r m : R) {x y : T} {u v : P}
    (hx : f x = π^h • inc u) (hy : f y = π^h • inc v)
    (given : π • y = m • (r • a x - x)) :
    π • v = m • (r • c u - u) := by
  have he := congrArg f given
  rw [map_smul,map_smul,map_sub,map_smul,af,hx,hy,map_smul] at he
  apply inj
  apply reg h
  dsimp only
  rw [map_smul,map_smul,map_sub,map_smul,ci,
    smul_comm (π^h) π,smul_comm (π^h) m,smul_sub,smul_comm (π^h) r]
  exact he

include reg inj in
theorem graph_close (a : Module.End R T) (b : Module.End R V) (c : Module.End R P)
    (af : ∀ x, f (a x) = b (f x)) (ci : ∀ x, inc (c x) = b (inc x))
    (image : ∀ z : V, π^d • z ∈ LinearMap.range f)
    (inside : ∀ z : V, π^e • z ∈ LinearMap.range inc)
    (enough : d + (1+e) ≤ n) (triv : ∀ x, a x - x ∈ multiples π n T)
    (r m : R) {x y : T} {u v : P}
    (hx : f x = π^h • inc u) (hy : f y = π^h • inc v)
    (given : π • y = m • ((1+π*r) • a x - x))
    (high : u ∈ multiples π q P) :
    v ∈ multiples π q P := by
  have small := projected_trivial reg f inc inj image inside a b c af ci enough triv
  exact graph_precision (regular_sub inc reg inj) ((1+π*r) • c) m
    (twist_trivial c r small) (graph f inc reg inj a b c af ci (1+π*r) m hx hy given) high

include reg inj in
theorem change_base {x y w : T} {u v z : P}
    (hx : f x = π^h • inc u) (hy : f y = π^h • inc v) (hw : f w = π^h • inc z)
    (step : y - x = π • w) : v - u = π • z := by
  apply inj
  apply reg h
  dsimp only
  rw [map_sub,map_smul,smul_sub,smul_comm (π^h) π,← hx,← hy,← hw,← map_sub,step,map_smul]

include reg inj in
theorem next_zero {x y w : T} {u v z : P}
    (hx : f x = π^h • inc u) (hy : f y = π^h • inc v) (hw : f w = π^h • inc z)
    (step : y - x = π • w) (zero : v ∈ multiples π 1 P) :
    u ∈ multiples π 1 P := by
  have eh := change_base f inc reg inj hx hy hw step
  have near : v-u ∈ multiples π 1 P := ⟨z,by rw [pow_one,eh]⟩
  simpa only [sub_sub_cancel] using Submodule.sub_mem _ zero near

end Scaled
end QAInterp
#print axioms QAInterp.Scaled.graph
#print axioms QAInterp.Scaled.graph_close
#print axioms QAInterp.Scaled.change_base
#print axioms QAInterp.Scaled.next_zero
