import Bridge.CyclicHeight
import Bridge.DiscShape
import Bridge.HaarFiniteCharacters

/-!
# The degree-p conductor has at most one squared factor

Use the all-character coordinates at the minimal group exponent.
This gives the tame square-free part and a wild depth at most two.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8500

namespace ECPoints.Conductor.Fields
open ECPoints.Discriminant ECPoints.PowerLocal.ConductorDepth
open ECPoints.Statement ECPoints.Conductor.HaarFinite Tame
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable (p : Nat.Primes) (hp : 3 ≤ p.val)
local notation "C" => Multiplicative (ZMod p.val)

theorem cyclic_group : IsPGroup p.val (C) :=
  IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card,ZMod.card])

theorem cyclic_exponent (a : (C)) : a ^ (p.val ^ 1) = 1 := by
  have e : Nat.card (C) = p.val ^ 1 := by simp [Nat.card_eq_fintype_card,ZMod.card]
  rw [← e,pow_card_eq_one']

theorem wild_two (w : Choices p 1 (C)) :
    depth p (wild w) (wild_bound w) ≤ 2 := by
  apply (depth_le_iff _ _ _).mpr
  intro i _ e
  change Wild.modPower p 1 (loc p i) = 1 at e
  rw [Tame.wild,MonoidHom.comp_apply,e,map_one]

include hp in
theorem cyclic_coordinates (φ : MarkedExt (C)) :
    ∃ (w : Choices p 1 (C)) (X : ℝ) (y : Tame.Sample (C) {p} X),
      combine w y = φ.val := by
  let X := (kwConductor (fixedField φ) : ℝ)
  let x : ↥(MarkedSpace (C) X) := ⟨φ, show (kwConductor (fixedField φ) : ℝ) ≤ X from le_rfl⟩
  let g := cyclic_group p
  obtain ⟨⟨w,y⟩,hy⟩ := realize_surjective (p := p) (n := 1) hp g
    (by decide) (cyclic_exponent p) (removeMark p hp g x)
  exact ⟨w,_,y,congrArg Subtype.val hy⟩

include hp in
theorem conductor_shape (φ : MarkedExt (C)) :
    Shape p.val (kwConductor (fixedField φ)) := by
  obtain ⟨w,_,y,eq⟩ := cyclic_coordinates p hp φ
  rw [fixedField,← eq,exact_conductor]
  exact prime_shape p.property (sample_pos y) (Finset.mem_filter.mp y.1.property).2
    (prime_out y) (wild_two p w)

include hp in
theorem conductor_shape_field (F : IntermediateField ℚ QB) (h : hasGroup (C) F) :
    Shape p.val (kwConductor F) := by
  obtain ⟨_,_,⟨e⟩⟩ := h
  simpa only [fixed_marking] using conductor_shape p hp (marking F e)

end ECPoints.Conductor.Fields

#print axioms ECPoints.Conductor.Fields.conductor_shape
#print axioms ECPoints.Conductor.Fields.conductor_shape_field
