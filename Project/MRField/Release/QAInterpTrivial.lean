import MRField.Release.QAInterpSplitField
import MRField.Release.QAInterpFaceGraph
import MRField.Release.QAInterpScaled

/-! Controlling the untwisted action in the trace lattice and in an
integral image with a bounded lattice change. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical

section
variable {R T V P : Type} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup V] [Module R V] [AddCommGroup P] [Module R P]
    {π : R} {d e n : ℕ}

theorem projected_trivial (reg : regular π V)
    (f : T →ₗ[R] V) (inc : P →ₗ[R] V) (inj : Function.Injective inc)
    (image : ∀ z : V, π^d • z ∈ LinearMap.range f)
    (inside : ∀ z : V, π^e • z ∈ LinearMap.range inc)
    (a : Module.End R T) (b : Module.End R V) (c : Module.End R P)
    (af : ∀ x, f (a x) = b (f x)) (ci : ∀ x, inc (c x) = b (inc x))
    (enough : d + (1+e) ≤ n) (triv : ∀ x, a x - x ∈ multiples π n T)
    (y : P) : c y - y ∈ multiples π 1 P := by
  obtain ⟨x,hx⟩ := image (inc y)
  refine scaled_digits reg f inc inj inside enough (triv x) ?_
  rw [map_sub,map_sub,ci,af,hx,map_smul,smul_sub]

theorem twist_trivial (a : Module.End R T) (b : R)
    (triv : ∀ x, a x - x ∈ multiples π 1 T)
    (x : T) : (1+π*b) • a x - x ∈ multiples π 1 T := by
  have e : (1+π*b) • a x - x = (a x - x) + π • b • a x := by
    rw [add_smul,one_smul,mul_smul]; abel
  rw [e]
  exact Submodule.add_mem _ (triv x) ⟨b • a x,by rw [pow_one]⟩

theorem graph_precision (reg : regular π T) (a : Module.End R T) (c : R)
    (triv : ∀ x, a x - x ∈ multiples π 1 T)
    {x y : T} (graph : π • y = c • (a x - x))
    (hx : x ∈ multiples π n T) : y ∈ multiples π n T := by
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨z,hz⟩ := triv v
  apply drop_digits reg (le_refl (1 + n))
  rw [pow_one,graph,map_smul,← smul_sub,hz]
  exact Submodule.smul_mem _ _ ⟨z,by rw [← mul_smul,← pow_add,add_comm]⟩

end

open Primes Auxiliary Primes.Cells
variable {k : Type} [Field k] [NumberField k] {p m t l n : ℕ}
    {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
    {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
    {r : e.Axes l} (F : r.Panel e.event) {j : Fin l}

omit [NumberField k] in
theorem fix_action (g : SAV.GK k) (hg : g ∈ fixTorsion A (p^n)) (z : Trace A p t) :
    actionOn A p t g z - z ∈ multiples (Coeff.pi p t) n (Trace A p t) := by
  apply (value_zero _ n).mp
  apply sub_eq_zero.mpr
  apply Subtype.ext
  funext i
  exact hg _ (congrFun (congrArg Subtype.val (trace_killed z n)) i)

theorem split_action (field : TrivialAt A (p^n) K) (y : F.OptionAt j) (D : Marks k)
    (g : SAV.GK k) (hg : g ∈ dec D (F.prime y)) (z : Trace A p t) :
    actionOn A p t g z - z ∈ multiples (Coeff.pi p t) n (Trace A p t) :=
  fix_action g (field g (split_dec F y D g hg)) z

theorem split_twist (field : TrivialAt A (p^n) K) (hn : 1 ≤ n)
    (y : F.OptionAt j) (D : Marks k) (g : SAV.GK k) (hg : g ∈ dec D (F.prime y))
    (a : Indices p t) (z : Trace A p t) :
    scalar p t a • actionOn A p t g z - z ∈ multiples (Coeff.pi p t) 1 (Trace A p t) := by
  rw [← digit_eq]
  exact twist_trivial (actionOn A p t g) (digit a)
    (fun x => weaken _ hn (split_action F field y D g hg x)) z

end QAInterp
#print axioms QAInterp.projected_trivial
#print axioms QAInterp.graph_precision
#print axioms QAInterp.fix_action
#print axioms QAInterp.split_action
#print axioms QAInterp.split_twist
