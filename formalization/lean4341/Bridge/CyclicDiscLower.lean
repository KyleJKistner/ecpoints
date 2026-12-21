import Bridge.CyclicDiscUpper
import Bridge.DiscLower

/-!
# Conductor-discriminant formula for cyclic fields of odd prime degree

The full character coordinates exhibit inertia at every prime of the
minimal modulus. At the wild prime we use the depth bound two. There
is no need to assume the depth is exactly two when it is nonzero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000

namespace ECPoints.Conductor.Fields
open ECPoints.Discriminant ECPoints.PowerLocal.ConductorDepth
open ECPoints.Statement ECPoints.Conductor.HaarFinite Tame
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable (p : Nat.Primes) (hp : 3 ≤ p.val)
local notation "C" => Multiplicative (ZMod p.val)

section
variable (F : IntermediateField ℚ QB) [NumberField F] [IsGalois ℚ F]
variable (e : Gal(F/ℚ) ≃* Multiplicative (ZMod p.val))
variable (w : Choices p 1 (Multiplicative (ZMod p.val))) {X : ℝ}
variable (y : Tame.Sample (Multiplicative (ZMod p.val)) {p} X) (eq : combine w y = (marking F e).val)

include eq in
theorem marked_hits (q : Nat.Primes) (i : GLoc q) (hi : i ∈ inertia q)
    (hn : combine w y (loc q i) ≠ 1) : Hits F q := by
  refine ⟨i,hi,fun he => hn ?_⟩
  rw [eq]
  change e ((loc q i).restrictNormal F) = 1
  rw [he,map_one]

private theorem label_ne_one {A : Type} [CommGroup A] [Fintype A] {q : Nat.Primes}
    {a : A} (h : a ∈ tameInertiaElems A q) : a ≠ 1 :=
  (Finset.mem_filter.mp h).2.1

include eq in
theorem tame_hits (q : Nat.Primes) (hq : q.val ∈ y.1.val.primeFactors) : Hits F q := by
  apply marked_hits p F e w y eq q (Tame.lift q) (lift_mem q)
  let r : ↥y.1.val.primeFactors := ⟨q.val,hq⟩
  change read (combine w y) (prime r) ≠ 1
  rw [combine_read]
  exact label_ne_one (label_mem y r).2

include eq in
theorem wild_hits (hn : depth p (Tame.wild w) (wild_bound w) ≠ 0) : Hits F p := by
  by_contra h
  apply hn
  apply (depth_eq_zero_iff p _ _).mpr
  intro i hi
  rw [← combine_wild w y i hi]
  exact of_not_not fun hne => h (marked_hits p F e w y eq p i hi hne)

include eq in
theorem conductor_coordinates :
    kwConductor F = cost w * y.1.val := by
  have hw := exact_conductor w y
  rw [eq] at hw
  change kwConductor (fixedField (marking F e)) = _ at hw
  rwa [fixed_marking] at hw

end

include hp in
theorem conductor_dvd_disc (F : IntermediateField ℚ QB) (h : hasGroup (C) F) :
    kwConductor F ^ (p.val - 1) ∣ discriminant F := by
  obtain ⟨hF,hg,⟨e⟩⟩ := h
  obtain ⟨w,_,y,he⟩ := cyclic_coordinates p hp (marking F e)
  rw [conductor_coordinates p F e w y he, discriminant,dite_eq_left hF]
  exact modulus_dvd F p (degree_cyclic p F ⟨hF,hg,⟨e⟩⟩)
    (sample_pos y) (Finset.mem_filter.mp y.1.property).2 (prime_out y) (wild_two p w)
    (tame_hits p F e w y he) (wild_hits p F e w y he)

include hp in
theorem conductor_discriminant : ConductorDiscriminant p := by
  intro F h
  exact Nat.dvd_antisymm (disc_dvd_conductor p hp F h) (conductor_dvd_disc p hp F h)

end ECPoints.Conductor.Fields

#print axioms ECPoints.Conductor.Fields.conductor_discriminant
