import Bridge.HaarFiniteJetTest

/-!
# Restriction of a one-pair test to a retract of its coefficient ring

The old ring has variables only for earlier successes. It is a retract
of the bookkeeping ring on all positions. Units, degree and the target's
high-order condition pass to the smaller ring. The evaluation transports
back whenever the slots and target lie in that retract.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.JetTest

open Selmer SwitchRing DualNumber TrivSqZeroExt
open scoped Selmer.Pairing

variable {k : Type} {C D Γ ι d R : Type*} [Field k] [CommRing C] [CommRing D]
  [Algebra k C] [Algebra k D]

theorem ker_power_map (f : C →ₐ[k] D) (τ : D →ₐ[k] k) {n : ℕ} {x : C}
    (hx : x ∈ RingHom.ker (τ.comp f).toRingHom ^ n) :
    f x ∈ RingHom.ker τ.toRingHom ^ n := by
  have h : Ideal.map f (RingHom.ker (τ.comp f).toRingHom) ≤ RingHom.ker τ.toRingHom :=
    Ideal.map_le_iff_le_comap.mpr (fun _ hmem => hmem)
  have hm := Ideal.mem_map_of_mem f hx
  rw [Ideal.map_pow] at hm
  exact (pow_le_pow_left' h n) hm

variable [Group Γ] {p : ℕ} [NeZero p] {ν : Γ →* Switches ι p}
  (J : JetTest k C d ν) (π : C →ₐ[k] D) (ι₀ : D →ₐ[k] C) (split : Function.LeftInverse π ι₀)

include split in
theorem restrict_nil (τ : D →ₐ[k] k) :
    RingHom.ker τ.toRingHom ^ (J.degree + 1) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have he : (τ.comp π).comp ι₀ = τ := AlgHom.ext fun y => by
    simp only [AlgHom.comp_apply, split y]
  have h := ker_power_map ι₀ (τ.comp π) (n := J.degree + 1) (x := x) (by rw [he]; exact hx)
  rw [J.nil, Ideal.mem_bot] at h
  exact Ideal.mem_bot.mpr (split.injective (h.trans (map_zero ι₀).symm))

/-- Use the old ring in the actual cochain comparison. -/
def restrictTo : JetTest k D d ν where
  t i := Pairing.mapDual π.toRingHom (J.t i)
  sq i := by rw [← map_pow, J.sq, map_zero]
  order := by
    have h := congrArg (Pairing.mapDual π.toRingHom) J.order
    rwa [map_natCast, map_zero] at h
  h := J.h
  eps := by
    rw [J.eps]
    apply TrivSqZeroExt.ext
    · exact map_zero π
    · exact map_one π
  other i hi := by
    change π (J.t i).snd = 0
    rw [J.other i hi, map_zero]
  η := J.η
  inverse := J.inverse
  units τ x hx := by
    have hi : (τ.comp π) (ι₀ x) ≠ 0 := by rw [AlgHom.comp_apply, split]; exact hx
    exact (split x) ▸ (J.units (τ.comp π) (ι₀ x) hi).map π
  degree := J.degree
  Z := J.Z.map π
  nil := J.restrict_nil π ι₀ split
  high τ a b := ker_power_map π τ (J.high (τ.comp π) a b)

variable [Fintype ι] [DecidableEq ι] [CommRing R]

theorem map_read (K : JetTest k D d ν) (ρ : R →+* k)
    (ht : ∀ i, Pairing.mapDual π.toRingHom (J.t i) = K.t i) :
    (Pairing.mapDual π.toRingHom).comp
        (readAt ((algebraMap C C[ε]).comp ((algebraMap k C).comp ρ)) J.t J.sq J.order) =
      readAt ((algebraMap D D[ε]).comp ((algebraMap k D).comp ρ)) K.t K.sq K.order := by
  rw [readAt, readAt, evalOver_comp]
  congr 1
  · apply RingHom.ext
    intro a
    apply TrivSqZeroExt.ext
    · exact π.commutes (ρ a)
    · exact map_zero π
  · apply MonoidHom.ext
    intro g
    change Pairing.mapDual π.toRingHom («prefix» J.t J.sq J.order g) =
      «prefix» K.t K.sq K.order g
    simp only [prefix_apply, map_prod, map_add, map_one, map_nsmul, ht]

theorem holds_map (K : JetTest k D d ν) {ρ : R →+* k}
    {Δ : Matrix d d (GroupRing R (Switches ι p))}
    (ht : ∀ i, Pairing.mapDual π.toRingHom (J.t i) = K.t i)
    (hZ : J.Z.map π = K.Z) (h : J.Holds ρ Δ) : K.Holds ρ Δ := by
  unfold Holds at h ⊢
  have hm := congrArg (fun M => M.map (Pairing.mapDual π.toRingHom)) h
  rw [Pairing.map_deform, Matrix.map_zero _ (map_zero _)] at hm
  apply Matrix.ext
  intro a b
  have he := congrArg (fun M => M a b) hm
  rw [Matrix.map_apply, Matrix.map_apply, ← RingHom.comp_apply, J.map_read π K ρ ht] at he
  change _ = Pairing.deform 0 (J.Z.map π) a b at he
  rw [hZ] at he
  exact he

theorem holds_of_restrict {ρ : R →+* k} {Δ : Matrix d d (GroupRing R (Switches ι p))}
    (ht : ∀ i, Pairing.mapDual ι₀.toRingHom (Pairing.mapDual π.toRingHom (J.t i)) = J.t i)
    (hZ : (J.Z.map π).map ι₀ = J.Z)
    (h : (J.restrictTo π ι₀ split).Holds ρ Δ) : J.Holds ρ Δ :=
  (J.restrictTo π ι₀ split).holds_map ι₀ J ht hZ h

end ECPoints.Conductor.HaarFinite.JetTest

#print axioms ECPoints.Conductor.HaarFinite.JetTest.restrictTo
#print axioms ECPoints.Conductor.HaarFinite.JetTest.holds_map
#print axioms ECPoints.Conductor.HaarFinite.JetTest.holds_of_restrict
