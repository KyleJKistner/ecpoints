import Bridge.PowerReplacementRationalSylow

/-!
# Transporting an orbit of subgroup differences

Images under embeddings and inverse images under surjections are
permitted. For the linear p-element test one uses the Sylow orbit
inside the subgroup cut out by all the abelian constraints.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open Subgroup
open scoped Pointwise
variable (p : Nat.Primes) {G : Type*} [Group G]

section Lift

variable {ι Y : Type*} [Group Y] {K : Subgroup G} {P : ι → Subgroup G}

theorem Orbit.map (o : Orbit K P) (f : G →* Y) (hf : Function.Injective f) :
    Orbit (K.map f) (fun i => (P i).map f) where
  le i := map_mono (o.le i)
  unique := by
    rintro _ i j hn ⟨x,hi,rfl⟩ hj
    rw [mem_map_iff_mem hf] at hn hj
    exact o.unique x i j hn hi hj
  transitive := by
    intro i j
    obtain ⟨a,ha⟩ := o.transitive i j
    refine ⟨f a,?_⟩
    rw [ha,map_map,map_map]
    congr 1
    ext g
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,
      map_mul,map_inv]

theorem Orbit.comap (o : Orbit K P) (f : Y →* G) (hf : Function.Surjective f) :
    Orbit (K.comap f) (fun i => (P i).comap f) where
  le i := comap_mono (o.le i)
  unique x i j hn hi hj := o.unique (f x) i j hn hi hj
  transitive := by
    intro i j
    obtain ⟨a,ha⟩ := o.transitive i j
    obtain ⟨b,rfl⟩ := hf a
    refine ⟨b,?_⟩
    rw [ha]
    ext y
    rw [mem_comap]
    constructor
    · rintro ⟨x,hx,e⟩
      refine ⟨b⁻¹ * y * b,?_,?_⟩
      · change f (b⁻¹ * y * b) ∈ P i
        rw [map_mul,map_mul,map_inv,← e]
        simpa only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,mul_assoc,
          inv_mul_cancel_left,inv_mul_cancel,mul_one,one_mul] using (show x ∈ P i from hx)
      · simp [MulAut.conj_apply,mul_assoc]
    · rintro ⟨x,hx,rfl⟩
      exact ⟨f x,hx,by simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,map_mul,map_inv]⟩

end Lift

variable [Finite G] (h : Nat.card G ∣ p.val * (p.val^2 - 1))
include h

theorem sylow_orbit : Orbit (⊥ : Subgroup G)
    (fun P : Sylow p.val G => (P : Subgroup G)) where
  le _ := bot_le
  unique := by
    intro x i j hn hi hj
    have ne : x ≠ 1 := hn
    exact Sylow.ext ((sylow_generated p h i hi ne).symm.trans (sylow_generated p h j hj ne))
  transitive := by
    intro i j
    obtain ⟨a,rfl⟩ := MulAction.exists_smul_eq G i j
    exact ⟨a,rfl⟩

theorem sylow_star (x : G) :
    star (⊥ : Subgroup G) (fun P : Sylow p.val G => (P : Subgroup G)) x ↔
      x ^ p.val = 1 ∧ x ≠ 1 := by
  constructor
  · rintro ⟨i,hi,hx⟩
    exact ⟨sylow_pow p h i hi,hx⟩
  · rintro ⟨e,hx⟩
    obtain ⟨i,hi⟩ := in_sylow p e hx
    exact ⟨i,hi,hx⟩

omit h

def embedded (U : Subgroup G) (P : Sylow p.val U) : Subgroup G :=
  (P : Subgroup U).map U.subtype

variable (U : Subgroup G) (hU : Nat.card U ∣ p.val * (p.val^2 - 1))
include hU

theorem embedded_orbit : Orbit ⊥ (embedded p U) := by
  have e := (sylow_orbit p hU).map U.subtype U.subtype_injective
  rw [Subgroup.map_bot] at e
  exact e

theorem embedded_star (x : G) : star ⊥ (embedded p U) x ↔
    x ∈ U ∧ x ^ p.val = 1 ∧ x ≠ 1 := by
  constructor
  · rintro ⟨i,⟨y,hy,rfl⟩,hn⟩
    have e := (sylow_star p hU y).mp ⟨i,hy,fun h => hn (congrArg U.subtype (show y = 1 from h))⟩
    exact ⟨y.property,by rw [← map_pow,e.1,map_one],hn⟩
  · rintro ⟨hu,he,hn⟩
    have hv : (⟨x,hu⟩ : U) ^ p.val = 1 := Subtype.ext he
    have ne : (⟨x,hu⟩ : U) ≠ 1 := fun h => hn (congrArg Subtype.val h)
    obtain ⟨P,hP⟩ := in_sylow p hv ne
    exact ⟨P,⟨_,hP,rfl⟩,hn⟩

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.Orbit.map
#print axioms ECPoints.Exclusion.PrimeIdeals.Orbit.comap
#print axioms ECPoints.Exclusion.PrimeIdeals.sylow_orbit
#print axioms ECPoints.Exclusion.PrimeIdeals.sylow_star
#print axioms ECPoints.Exclusion.PrimeIdeals.embedded_orbit
#print axioms ECPoints.Exclusion.PrimeIdeals.embedded_star
