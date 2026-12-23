import MRField.Release.Selmer.Primitive

/-!
# The submodules of discrete-coefficient continuous cochains in low degrees

These definitions use neighbourhood filters on an arbitrary domain. In the
intended application the domains are profinite groups, the filters are
their neighbourhood filters and the target is given the discrete topology.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ContinuousFibre
open Filter Primitive

variable {G W : Type*} (E V : Type*) [CommRing E] [AddCommGroup V] [Module E V]

def LC₃ (N : G → Filter G) (a : G → G → G → W) : Prop :=
  ∀ g h k, ∃ U ∈ N g, ∃ P ∈ N h, ∃ Q ∈ N k,
    ∀ g' ∈ U, ∀ h' ∈ P, ∀ k' ∈ Q, a g' h' k' = a g h k

def c1 (N : G → Filter G) : Submodule E (G → V) where
  carrier := {x | LC₁ N x}
  zero_mem' := fun _ => Eventually.of_forall fun _ => rfl
  add_mem' := fun {_ _} ha hb g => ((ha g).and (hb g)).mono fun _ e =>
    congrArg₂ (· + ·) e.1 e.2
  smul_mem' r _ ha g := (ha g).mono fun _ e => congrArg (r • ·) e

def c2 (N : G → Filter G) : Submodule E (G → G → V) where
  carrier := {x | LC₂ N x}
  zero_mem' := fun _ _ => ⟨Set.univ,univ_mem,Set.univ,univ_mem,fun _ _ _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb g h
    obtain ⟨U,hU,P,hP,f⟩ := ha g h
    obtain ⟨U',hU',P',hP',f'⟩ := hb g h
    refine ⟨U ∩ U',inter_mem hU hU',P ∩ P',inter_mem hP hP',?_⟩
    intro g' hg h' hh
    exact congrArg₂ (· + ·) (f g' hg.1 h' hh.1) (f' g' hg.2 h' hh.2)
  smul_mem' := by
    intro r a ha g h
    obtain ⟨U,hU,P,hP,f⟩ := ha g h
    exact ⟨U,hU,P,hP,fun i hi j hj => congrArg (r • ·) (f i hi j hj)⟩

def c3 (N : G → Filter G) : Submodule E (G → G → G → V) where
  carrier := {x | LC₃ N x}
  zero_mem' := fun _ _ _ => ⟨Set.univ,univ_mem,Set.univ,univ_mem,Set.univ,univ_mem,
    fun _ _ _ _ _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb g h k
    obtain ⟨U,hU,P,hP,Q,hQ,f⟩ := ha g h k
    obtain ⟨U',hU',P',hP',Q',hQ',f'⟩ := hb g h k
    refine ⟨U ∩ U',inter_mem hU hU',P ∩ P',inter_mem hP hP',Q ∩ Q',inter_mem hQ hQ',?_⟩
    intro g' hg h' hh k' hk
    exact congrArg₂ (· + ·) (f g' hg.1 h' hh.1 k' hk.1) (f' g' hg.2 h' hh.2 k' hk.2)
  smul_mem' := by
    intro r a ha g h k
    obtain ⟨U,hU,P,hP,Q,hQ,f⟩ := ha g h k
    exact ⟨U,hU,P,hP,Q,hQ,fun i hi j hj l hl => congrArg (r • ·) (f i hi j hj l hl)⟩

end Selmer.ContinuousFibre

#print axioms Selmer.ContinuousFibre.c1
#print axioms Selmer.ContinuousFibre.c2
#print axioms Selmer.ContinuousFibre.c3
