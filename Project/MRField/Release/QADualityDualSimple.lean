import MRField.Release.QADualitySimple

/-!
# Simple images of adjoint idempotents

Inside a semisimple representation, a nonzero equivariant idempotent
has simple image precisely when it has no nonzero proper subprojection.
This test is unchanged by any anti-involution of the commutant.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace QADuality.Constituents
open OAI.NumberTheory.Transcendence.Groups Module
open scoped Classical
variable {k G V : Type} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} {E P : Module.End k V}

theorem Simple.rigid (h : Simple ρ (LinearMap.range E)) (g : Idem ρ P)
    (t : Inside E P) (nz : P ≠ 0) : P = E := by
  have eq := h.minimal _ t.le g.stable (mt LinearMap.range_eq_bot.mp nz)
  apply LinearMap.ext
  intro x
  have mem : E x ∈ LinearMap.range P := eq.symm ▸ LinearMap.mem_range_self E x
  exact (DFunLike.congr_fun t.right x).symm.trans (g.fixed mem)

variable [FiniteDimensional k V]

theorem simple_iff (ss : ρ.IsSemisimpleRepresentation) (h : Idem ρ E) :
    Simple ρ (LinearMap.range E) ↔
      E ≠ 0 ∧ ∀ P, Idem ρ P → Inside E P → P ≠ 0 → P = E := by
  refine ⟨fun hs => ⟨mt LinearMap.range_eq_bot.mpr hs.nonzero,fun _ => hs.rigid⟩,?_⟩
  rintro ⟨nz,minimal⟩
  obtain ⟨P,hP,t,hs⟩ := split ss h nz
  rw [← minimal P hP t (mt LinearMap.range_eq_bot.mpr hs.nonzero)]
  exact hs

variable {B : Type*} [Ring B] (f : B →+* Module.End k V)
    (ι : B → B)

theorem adjoint_simple (ss : ρ.IsSemisimpleRepresentation)
    (inj : Function.Injective f)
    (span : ∀ E, (∀ g, Commute E (ρ g)) → E ∈ Set.range f)
    (comm : ∀ x g, Commute (f x) (ρ g))
    (z : ι 0 = 0) (mul : ∀ a b, ι (a*b) = ι b * ι a) (inv : Function.Involutive ι)
    {x : B} (sq : IsIdempotentElem x) (h : Simple ρ (LinearMap.range (f x))) :
    Simple ρ (LinearMap.range (f (ι x))) := by
  have id (a : B) (ha : a*a = a) : Idem ρ (f (ι a)) := by
    refine ⟨?_,comm _⟩
    rw [← map_mul,← mul,ha]
  have nz (a : B) (ne : f a ≠ 0) : f (ι a) ≠ 0 := by
    intro e
    have ez : ι a = ι 0 := inj (e.trans (by rw [z,map_zero]))
    exact ne (by rw [inv.injective ez,map_zero])
  apply (simple_iff ss (id x sq)).mpr
  refine ⟨nz _ (mt LinearMap.range_eq_bot.mpr h.nonzero),?_⟩
  intro P hP t ne
  obtain ⟨a,rfl⟩ := span P hP.equiv
  have ha : a*a = a := inj (by rw [map_mul,hP.square])
  have hr : a * ι x = a := inj (by rw [map_mul,t.right])
  have hl : ι x * a = a := inj (by rw [map_mul,t.left])
  have le : Inside (f x) (f (ι a)) := by
    have l := congrArg ι hr
    have r := congrArg ι hl
    rw [mul,inv] at l r
    exact ⟨by rw [← map_mul,l],by rw [← map_mul,r]⟩
  have eq := congrArg ι (inj (h.rigid (id a ha) le (nz a ne)))
  rw [inv] at eq
  exact congrArg f eq

end QADuality.Constituents
#print axioms QADuality.Constituents.Simple.rigid
#print axioms QADuality.Constituents.simple_iff
#print axioms QADuality.Constituents.adjoint_simple
