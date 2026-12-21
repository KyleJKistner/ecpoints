import Bridge.HaarFiniteWildKernel
import Bridge.PowerLocalTameCyclFactor
import Bridge.ProcyclicInertiaGeneration
import Bridge.NorthDensity

/-!
# Patching rational inertia characters

For an odd p-group the inertia restriction at p factors through units
modulo p^(n+1), where p^n kills the group. At every other prime it
factors through the residue units. A locally constant global character
is the finite product of their cyclotomic lifts.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8600

namespace ECPoints.Conductor.HaarFinite
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.PowerLocal ECPoints.Global.NorthBridge
open Function Filter
open scoped Topology Classical

variable {G : Type} [CommGroup G] [Finite G]

namespace Wild
variable (p : Nat.Primes) (n : ℕ)

def residue : (inertia p) →* (ZMod (p.val^(n+1)))ˣ :=
  (modPower p n).comp ((loc p).comp (inertia p).subtype)

theorem residue_onto : Surjective (residue p n) := by
  intro u
  obtain ⟨g,hg,he⟩ := onto p n u
  exact ⟨⟨g,hg⟩,he⟩

theorem factor (hp : 3 ≤ p.val) (hn : 0 < n) (exp : ∀ a : G, a ^ (p.val^n) = 1)
    (f : GQ →* G) (lc : IsLocallyConstant f) :
    ∃! t : (ZMod (p.val^(n+1)))ˣ →* G,
      ∀ i ∈ inertia p, t (modPower p n (loc p i)) = f (loc p i) := by
  let F := f.comp ((loc p).comp (inertia p).subtype)
  have ker : (residue p n).ker ≤ F.ker :=
    fun i hi => kernel p n hp hn exp f lc i.val i.property hi
  let u : {u : inertia p →* G // (residue p n).ker ≤ u.ker} := ⟨F,ker⟩
  let e := (residue p n).liftOfSurjective (G₃ := G) (residue_onto p n)
  have hs (i : inertia p) : e u (residue p n i) = F i :=
    MonoidHom.liftOfRightInverse_comp_apply (residue p n) _
      (rightInverse_surjInv (residue_onto p n)) u i
  refine ⟨e u,fun i hi => hs ⟨i,hi⟩,?_⟩
  intro t ht
  apply MonoidHom.ext
  intro x
  obtain ⟨i,rfl⟩ := residue_onto p n x
  exact (ht i.val i.property).trans (hs i).symm

theorem away {q : Nat.Primes} (hne : p ≠ q) {i : GLoc q} (hi : i ∈ inertia q) :
    modPower p n (loc q i) = 1 := by
  rw [modPower,MonoidHom.comp_apply,North.cycl_unram hne hi,map_one]

end Wild

namespace Patching

omit [Finite G] in
theorem determined (f g : GQ →* G) (lf : IsLocallyConstant f) (lg : IsLocallyConstant g)
    (h : ∀ q, ∀ i ∈ inertia q, f (loc q i) = g (loc q i)) : f = g := by
  have htop : (f/g).range ≤ ⊥ := by
    rw [InertiaGeneration.range_eq _ (lf.div lg)]
    refine iSup_le (fun q => ?_)
    rintro _ ⟨i,hi,rfl⟩
    exact Subgroup.mem_bot.mpr (div_eq_one.mpr (h q i hi))
  ext x
  exact div_eq_one.mp (Subgroup.mem_bot.mp (htop ⟨x,rfl⟩))

omit [Finite G] in
theorem product_lc {J : Type} (h : J → GQ →* G) (lh : ∀ j, IsLocallyConstant (h j))
    (s : Finset J) : IsLocallyConstant (∏ j ∈ s, h j : GQ →* G) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact IsLocallyConstant.const _
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (lh j).mul ih

/-- One global lift per inertia subgroup, unramified everywhere else. -/
theorem separate (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (n : ℕ) (hn : 0 < n) (exp : ∀ a : G, a ^ (p.val^n) = 1)
    (f : GQ →* G) (lc : IsLocallyConstant f) (q : Nat.Primes) :
    ∃ h : GQ →* G, IsLocallyConstant h ∧
      (∀ i ∈ inertia q, h (loc q i) = f (loc q i)) ∧
      (∀ r, q ≠ r → ∀ i ∈ inertia r, h (loc r i) = 1) ∧
      (∀ g, Wild.modPower p n g = 1 → cycl₁ q g = 1 → h g = 1) := by
  by_cases e : q = p
  · subst q
    obtain ⟨t,ht,_⟩ := Wild.factor p n hp hn exp f lc
    refine ⟨t.comp (Wild.modPower p n), (Wild.modPower_lc p n).comp t, ht, ?_, ?_⟩
    · intro r hr i hi
      rw [MonoidHom.comp_apply,Wild.away p n hr hi,map_one]
    · intro g hg _
      rw [MonoidHom.comp_apply,hg,map_one]
  · obtain ⟨t,ht,_⟩ := TameCycl.factor p q e hG f lc
    refine ⟨t.comp (cycl₁ q),
      ((IsLocallyConstant.iff_continuous _).mpr (continuous_cycl₁ q)).comp t,ht,?_,?_⟩
    · intro r hr i hi
      rw [MonoidHom.comp_apply,cycl₁_unram hr hi,map_one]
    · intro g _ hg
      rw [MonoidHom.comp_apply,hg,map_one]

end Patching
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.Wild.factor
#print axioms ECPoints.Conductor.HaarFinite.Patching.determined
