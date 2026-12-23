import MRField.Release.Selmer.ProjectiveTables
import MRField.Release.Selmer.ContinuousFibreSpace

/-!
# From admissible tables to the low continuous cochains

All the modules use the prescribed neighborhood filters. No finite
record of the global group is substituted for the continuous complex.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ProjectiveTables
open Filter TraceExtension ContinuousFibre Primitive

section Single
variable {G V E : Type*} [CommRing E] [AddCommGroup V] [Module E V]

theorem eventually_coords {U ι : Type*} {N : Filter G} [Fintype ι]
    {z : G → ι → U} {a : ι → U} (h : ∀ i, ∀ᶠ x in N, z x i = a i) :
    ∀ᶠ x in N, z x = a := by
  classical
  have partialEq (s : Finset ι) : ∀ᶠ x in N, ∀ i ∈ s, z x i = a i := by
    induction s using Finset.induction_on with
    | empty => exact Eventually.of_forall (by simp)
    | @insert j s hj ih =>
      exact ((h j).and ih).mono fun x hx i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hx.1
        · exact hx.2 i hi
  exact (partialEq Finset.univ).mono fun x hx => funext fun i => hx i (Finset.mem_univ _)

variable (k : Type*) [Field k] [Algebra k E] [FiniteDimensional k E]
    (N : G → Filter G) {ι : Type*} [Fintype ι] (b : V ≃ₗ[E] (ι → E))

def continuousIso :
    (c1 E V N) ≃ₗ[E] (ι → admitted E (localSpace N k)) where
  toFun f i := ⟨fun g => b (f.val g) i, by
    apply (continuous_iff k E N _).mpr
    intro g
    exact (f.property g).mono fun x hx => congrArg (fun v => b v i) hx⟩
  invFun c := ⟨fun g => b.symm (fun i => (c i).val g), by
    intro g
    have e (i : ι) := ((continuous_iff k E N _).mp (c i).property) g
    exact (eventually_coords (z := fun x i => (c i).val x) (a := fun i => (c i).val g)
      e).mono (fun x hx => congrArg b.symm hx)⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact b.symm_apply_apply (f.val x)
  right_inv c := by
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (b.apply_symm_apply (fun j => (c j).val x)) i
  map_add' := by
    intro f g
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (map_add b (f.val x) (g.val x)) i
  map_smul' := by
    intro r f
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (map_smul b r (f.val x)) i

include k in
theorem c1_projective [Module.Free E V] [Module.Finite E V] :
    Module.Projective E (c1 E V N) := by
  letI := admitted_free E (localSpace N k)
  letI := pi_module (E := E) (fun _ : Module.Free.ChooseBasisIndex E V =>
    ↥(admitted E (localSpace N k)))
  exact Module.Projective.of_equiv (continuousIso k N (Module.Free.chooseBasis E V).equivFun).symm

end Single


section Several
variable {G H V : Type*}

private theorem rectangle {U : Filter G} {V : Filter H} {S : Set (G × H)} :
    S ∈ U ×ˢ V ↔ ∃ P ∈ U, ∃ Q ∈ V, ∀ g ∈ P, ∀ h ∈ Q, (g,h) ∈ S := by
  constructor
  · rintro ⟨A, ⟨P,hP,hA⟩, B, ⟨Q,hQ,hB⟩, rfl⟩
    exact ⟨P,hP,Q,hQ,fun g hg h hh =>
      ⟨hA (show (g,h) ∈ Prod.fst ⁻¹' P from hg),hB (show (g,h) ∈ Prod.snd ⁻¹' Q from hh)⟩⟩
  · rintro ⟨P,hP,Q,hQ,f⟩
    exact mem_inf_of_inter (preimage_mem_comap hP) (preimage_mem_comap hQ)
      fun ⟨g,h⟩ e => f g e.1 h e.2

variable (N : G → Filter G)

def pairFilter (x : G × G) : Filter (G × G) := N x.1 ×ˢ N x.2
def tripleFilter (x : G × G × G) : Filter (G × G × G) :=
  N x.1 ×ˢ pairFilter N x.2

theorem pair_iff (a : G → G → V) :
    LC₁ (pairFilter N) (fun p => a p.1 p.2) ↔ LC₂ N a := by
  constructor
  · intro h g l
    exact rectangle.mp (h (g,l))
  · rintro h ⟨g,l⟩
    exact rectangle.mpr (h g l)

theorem triple_iff (a : G → G → G → V) :
    LC₁ (tripleFilter N) (fun p => a p.1 p.2.1 p.2.2) ↔ LC₃ N a := by
  constructor
  · intro h g l r
    obtain ⟨P,hP,S,hS,f⟩ := rectangle.mp (h (g,l,r))
    obtain ⟨Q,hQ,T,hT,hQT⟩ := rectangle.mp hS
    exact ⟨P,hP,Q,hQ,T,hT,fun x hx y hy z hz => f x hx (y,z) (hQT y hy z hz)⟩
  · rintro h ⟨g,l,r⟩
    obtain ⟨P,hP,Q,hQ,T,hT,f⟩ := h g l r
    exact rectangle.mpr ⟨P,hP, Set.prod Q T,
      rectangle.mpr ⟨Q,hQ,T,hT, fun _ i _ j => ⟨i,j⟩⟩,
      fun x hx yz hyz => f x hx yz.1 hyz.1 yz.2 hyz.2⟩

variable (E V : Type*) [CommRing E] [AddCommGroup V] [Module E V]

def pairIso : (c1 E V (pairFilter N)) ≃ₗ[E] (c2 E V N) where
  toFun a := ⟨fun g h => a.val (g,h),(pair_iff N _).mp a.property⟩
  invFun a := ⟨fun p => a.val p.1 p.2,(pair_iff N a.val).mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tripleIso : (c1 E V (tripleFilter N)) ≃ₗ[E] (c3 E V N) where
  toFun a := ⟨fun g h l => a.val (g,h,l),(triple_iff N _).mp a.property⟩
  invFun a := ⟨fun p => a.val p.1 p.2.1 p.2.2,(triple_iff N a.val).mpr a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Several

variable (k : Type*) [Field k] {G E V : Type*} [CommRing E] [AddCommGroup V]
    [Module E V] [Algebra k E] [FiniteDimensional k E] [Module.Free E V]
    [Module.Finite E V] (N : G → Filter G)

include k in
theorem c2_projective : Module.Projective E (c2 E V N) := by
  letI := c1_projective (E := E) (V := V) k (pairFilter N)
  exact Module.Projective.of_equiv (pairIso N E V)

include k in
theorem c3_projective : Module.Projective E (c3 E V N) := by
  letI := c1_projective (E := E) (V := V) k (tripleFilter N)
  exact Module.Projective.of_equiv (tripleIso N E V)

end Selmer.ProjectiveTables

#print axioms Selmer.ProjectiveTables.continuousIso
#print axioms Selmer.ProjectiveTables.c1_projective
#print axioms Selmer.ProjectiveTables.c2_projective
#print axioms Selmer.ProjectiveTables.c3_projective
