import Bridge.PowerReplacementRationalTriple

/-!
# Descending subgroup tests through a finite observation

The ambient observation map need not be onto. The subgroup cut out
by the side conditions is allowed to have infinite index upstairs.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open Subgroup
variable {G Y : Type*} [Group G] [Group Y] {ι : Type*}
    {K : Subgroup G} {P : ι → Subgroup G}

theorem image_mem (f : G →* Y) {U : Subgroup G} (h : f.ker ≤ U) (g : G) :
    f g ∈ U.map f ↔ g ∈ U := by
  rw [←Subgroup.mem_comap,Subgroup.comap_map_eq_self h]

theorem Orbit.image (o : Orbit K P) (f : G →* Y) (hf : f.ker ≤ K) :
    Orbit (K.map f) (fun i => (P i).map f) where
  le i := Subgroup.map_mono (o.le i)
  unique := by
    rintro _ i j hn ⟨x,hi,rfl⟩ hj
    rw [image_mem f hf] at hn
    rw [image_mem f (hf.trans (o.le j))] at hj
    exact o.unique x i j hn hi hj
  transitive := by
    intro i j
    obtain ⟨a,ha⟩ := o.transitive i j
    refine ⟨f a,?_⟩
    rw [ha,Subgroup.map_map,Subgroup.map_map]
    congr 1
    ext g
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,map_mul,map_inv]

theorem star_image (f : G →* Y) (hf : f.ker ≤ K) (R : Y → Prop)
    (restrict : ∀ y, R y → ∃ g, f g = y) (test : ∀ g, R (f g) ↔ star K P g) (y : Y) :
    R y ↔ star (K.map f) (fun i => (P i).map f) y := by
  constructor
  · intro h
    obtain ⟨g,rfl⟩ := restrict y h
    obtain ⟨i,hi,hk⟩ := (test g).mp h
    exact ⟨i,⟨g,hi,rfl⟩,mt (image_mem f hf g).mp hk⟩
  · rintro ⟨i,⟨g,hi,rfl⟩,hn⟩
    exact (test g).mpr ⟨i,hi,mt (image_mem f hf g).mpr hn⟩

variable (p : Nat.Primes) [Finite Y] (hY : Nat.card Y ∣ p.val * (p.val^2 - 1))

include hY in
theorem projected_star (f : G →* Y) (g : G) :
    star f.ker (fun i : Sylow p.val Y => (i : Subgroup Y).comap f) g ↔
      (f g) ^ p.val = 1 ∧ f g ≠ 1 :=
  sylow_star p hY (f g)

include hY in
theorem projected_orbit (f : G →* Y) (hf : Function.Surjective f) :
    Orbit f.ker (fun i : Sylow p.val Y => (i : Subgroup Y).comap f) :=
  (sylow_orbit p hY).comap f hf

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.image_mem
#print axioms ECPoints.Exclusion.PrimeIdeals.Orbit.image
#print axioms ECPoints.Exclusion.PrimeIdeals.star_image
#print axioms ECPoints.Exclusion.PrimeIdeals.projected_star
#print axioms ECPoints.Exclusion.PrimeIdeals.projected_orbit
