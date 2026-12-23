import MRField.Release.Selmer.ProjectiveTablesContinuous

/-!
# Reduction of continuous cochains

The pointwise ideal condition descends to the cochain module because
one fixed list of scalars suffices for all values. Choosing decompositions
as functions of the values preserves local constancy. The same observation
lifts continuous cochains through any surjection of coefficient sets.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ProjectiveTables
open ContinuousFibre Primitive

section Lift
variable {G V W : Type*} {N : G → Filter G} {p : V → W}

theorem c1_lift (hp : Function.Surjective p) {x : G → W} (hx : LC₁ N x) :
    ∃ y : G → V, LC₁ N y ∧ ∀ g, p (y g) = x g := by
  choose f hf using hp
  exact ⟨f ∘ x, fun g => (hx g).mono fun _ e => congrArg f e, fun g => hf (x g)⟩

theorem c2_lift (hp : Function.Surjective p) {z : G → G → W} (hz : LC₂ N z) :
    ∃ y : G → G → V, LC₂ N y ∧ ∀ g h, p (y g h) = z g h := by
  obtain ⟨y,hy,e⟩ := c1_lift hp ((pair_iff N z).mpr hz)
  exact ⟨fun g h => y (g,h), (pair_iff N _).mp hy, fun g h => e (g,h)⟩

theorem c3_lift (hp : Function.Surjective p) {z : G → G → G → W} (hz : LC₃ N z) :
    ∃ y : G → G → G → V, LC₃ N y ∧ ∀ g h l, p (y g h l) = z g h l := by
  obtain ⟨y,hy,e⟩ := c1_lift hp ((triple_iff N z).mpr hz)
  exact ⟨fun g h l => y (g,h,l), (triple_iff N _).mp hy, fun g h l => e (g,h,l)⟩

end Lift

variable {E V W G : Type*} [CommRing E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] (I : Ideal E)

theorem map_mem (u : V →ₗ[E] W) {x : V} (hx : x ∈ I • (⊤ : Submodule E V)) :
    u x ∈ I • (⊤ : Submodule E W) := by
  have hm := Submodule.mem_map_of_mem (f := u) hx
  rw [Submodule.map_smul''] at hm
  exact Submodule.smul_mono le_rfl le_top hm

theorem equiv_mem (u : V ≃ₗ[E] W) (x : W) :
    x ∈ I • (⊤ : Submodule E W) ↔ u.symm x ∈ I • (⊤ : Submodule E V) := by
  refine ⟨fun h => map_mem I u.symm.toLinearMap h, fun h => ?_⟩
  simpa using map_mem I u.toLinearMap h

theorem ideal_expansion [Fintype ↥I] {x : V} (hx : x ∈ I • (⊤ : Submodule E V)) :
    ∃ y : I → V, ∑ r : I, r.val • y r = x := by
  classical
  refine Submodule.smul_induction_on (p := fun z => ∃ y : I → V, ∑ r : I, r.val • y r = z) hx ?_ ?_
  · intro r hr v _
    refine ⟨fun a => if a = ⟨r,hr⟩ then v else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem ⟨r,hr⟩ (Finset.mem_univ _)]
    · simp
    · intro a _ ha
      simp [ha]
  · intro x y hx hy
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hu, hv]⟩

variable [Finite E] {N : G → Filter G}

theorem c1_mem (x : c1 E V N) :
    x ∈ I • (⊤ : Submodule E (c1 E V N)) ↔ ∀ g, x.val g ∈ I • (⊤ : Submodule E V) := by
  constructor
  · intro hx g
    exact map_mem I ((LinearMap.proj g).comp (c1 E V N).subtype) hx
  · intro h
    letI := Fintype.ofFinite ↥I
    choose y hy using fun a : ↥(I • (⊤ : Submodule E V)) => ideal_expansion I a.property
    let f (g : G) : ↥(I • (⊤ : Submodule E V)) := ⟨x.val g,h g⟩
    let u (r : I) : c1 E V N := ⟨fun g => y (f g) r, fun g =>
      (x.property g).mono fun l e => congrArg (fun a => y a r)
        (show f l = f g from Subtype.ext e)⟩
    have e : ∑ r : I, r.val • u r = x := by
      apply Subtype.ext
      funext g
      rw [Submodule.coe_sum, Finset.sum_apply]
      exact hy (f g)
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul i.property Submodule.mem_top

theorem c2_mem (x : c2 E V N) :
    x ∈ I • (⊤ : Submodule E (c2 E V N)) ↔ ∀ g h, x.val g h ∈ I • (⊤ : Submodule E V) := by
  rw [equiv_mem I (pairIso N E V), c1_mem I]
  exact ⟨fun h g l => h (g,l), fun h p => h p.1 p.2⟩

theorem c3_mem (x : c3 E V N) :
    x ∈ I • (⊤ : Submodule E (c3 E V N)) ↔ ∀ g h r, x.val g h r ∈ I • (⊤ : Submodule E V) := by
  rw [equiv_mem I (tripleIso N E V), c1_mem I]
  exact ⟨fun h g l r => h (g,l,r), fun h p => h p.1 p.2.1 p.2.2⟩

end Selmer.ProjectiveTables

#print axioms Selmer.ProjectiveTables.c1_lift
#print axioms Selmer.ProjectiveTables.c2_lift
#print axioms Selmer.ProjectiveTables.c3_lift
#print axioms Selmer.ProjectiveTables.c1_mem
#print axioms Selmer.ProjectiveTables.c2_mem
#print axioms Selmer.ProjectiveTables.c3_mem
