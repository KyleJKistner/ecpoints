import Selmer.SectionOmission
import Selmer.SpanLocal
import Selmer.SpanModels

/-!
# The omission section in the excision span

The cochain sections are constructed at the omitted places using
Frobenius minus one. Their global components are unchanged, so matching
basis classes can be tested using just the global inflation map.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.Retain.Silent

open Filter Boundary Subcomplex ContinuousFibre ScalarRealization.Compact

variable {Γ S T E V : Type*} [Group Γ] [CommRing E] [AddCommGroup V] [Module E V]
  {A : Sites Γ S} {L : Γ →* Module.End E V}
  {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {e : Retain S T} {F : Diagram A L N O}
  {K : Diagram (e.old A) L N (e.filters A O)}

theorem of_procyclic
    (old : ∀ t, F.pos (e.i t) = K.pos t)
    (pro : ∀ v ∉ Set.range e.i, Procyclic (O v))
    (sep : ∀ v ∉ Set.range e.i, ∀ x y, x ≠ y →
      ∃ U ∈ O v x, ∃ V ∈ O v y, Disjoint U V)
    (invert : ∀ v ∉ Set.range e.i,
      Function.Bijective ((L (A.loc v (A.fr v)) - LinearMap.id) : Module.End E V)) :
    e.Silent F K where
  pos := old
  central := fun v hv g => (pro v hv).commutative (F.local_mul v) (sep v hv) _ g
  invert := invert
  mem := fun v hv _ h => (pro v hv).center _ h

variable (J : e.Silent F K)

include J in
theorem good [StarRing E] (f : Translation.Form E V) (χ : Γ →* E)
    (old : ∀ t, (K.pos t).Good f (χ.comp ((e.old A).loc t)))
    (zero : ∀ v ∉ Set.range e.i, (F.pos v).u1 = ⊥ ∧ (F.pos v).u2 = ⊥) :
    ∀ v, (F.pos v).Good f (χ.comp (A.loc v)) := by
  intro v
  by_cases hv : v ∈ Set.range e.i
  · obtain ⟨t,rfl⟩ := hv
    rw [J.pos]
    exact old t
  refine Or.inr ⟨(zero v hv).2,?_⟩
  intro x hx y _
  rw [(zero v hv).1, Submodule.mem_bot] at hx
  refine ⟨0,fun _ => Eventually.of_forall fun _ => rfl,?_⟩
  funext g h
  simp [Bar.s1,Bar.cup11,hx]


/-- Actual silent-place section of omission. -/
def span : SpanSection J.fits where
  one := J.one
  two := J.two
  comm := J.comm
  cycles := J.cycles
  left := J.drop_one
  right := J.drop_two

variable {Λ U : Type*} [Group Λ] {D : Sites Λ U} {r : Arrow A D}
  {L' : Λ →* Module.End E V} {N' : Λ → Filter Λ} {O' : ∀ v, D.D v → Filter (D.D v)}
  {H : Diagram D L' N' O'} (P : r.Fits F H)

theorem global_forward (x : K.X) :
    (J.span.forward P x).val.1 = x.val.1 ∘ r.φ := rfl

theorem global_second (z : K.Y) :
    (J.span.second P z).val.1 = (fun a b => z.val.1 (r.φ a) (r.φ b)) := rfl

end Selmer.ExcisionTrace.Retain.Silent

#print axioms Selmer.ExcisionTrace.Retain.Silent.span
#print axioms Selmer.ExcisionTrace.Retain.Silent.of_procyclic
