import Selmer.OldPrimes

/-!
# Independence of the old Kummer correction from the selected marks

A new pair of places may involve different decomposition records, local
primitives and normalized tame generators. It suffices that the new old-site
inertia images are contained in the old ones and that the old Kummer characters
agree on the cyclotomic kernel. This is the comparison needed when varying a marked prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open Selmer Frobenius OldPrimes Boundary

variable {R W Γ ι S : Type*} [CommRing R] [Group Γ] [StarRing R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {A A' : Sites Γ S} {old : Finset S} (c : Cochain f Γ ι)
  (K : Kummer A c.χ old) (K' : Kummer A' c.χ old)
  {u u' : S → ι → W} (hu : OldData A old c u) (hu' : OldData A' old c u')
  (inert : ∀ v : old, ∀ a' ∈ A'.inertia v, ∃ a ∈ A.inertia v, A.loc v a = A'.loc v a')
  (hk : ∀ g, c.χ g = 1 → ∀ v, K'.κ v g = K.κ v g)

include hu hu' inert hk in
theorem old_coeff_eq :
    K'.coeff c u' = K.coeff c u := by
  have split := (K.split_iff c u hu _).mpr (rfl : K.coeff c u = _)
  let b := K.subtract c (K.coeff c u)
  have correction (g : Γ) (hg : c.χ g = 1) :
      K.correction (K.coeff c u) g = K'.correction (K.coeff c u) g := by
    simp only [Kummer.correction, hk g hg]
  funext v
  obtain ⟨a, ha, he⟩ := inert v _ (K'.inertia v)
  have hzero : b.Z (A.loc v a) (u v) = 0 := by
    ext i j
    exact (split v).2.2 i j a ha
  have hp : b.Primitive (A'.loc v (K'.τ v)) (u v) := by
    rw [← he]
    exact (hu v).1 a
  rw [he, b.Z_independent ((hu' v).2 _) hp ((hu' v).1 _)] at hzero
  unfold b Kummer.subtract at hzero
  rw [c.normalize_Z, correction _ ((hu' v).2 _), K'.correction_at] at hzero
  exact sub_eq_zero.mp hzero

include hu hu' inert hk in
theorem old_subtracted_value_eq (g : Γ) (hg : c.χ g = 1) :
    (K'.subtract c (K'.coeff c u')).value g = (K.subtract c (K.coeff c u)).value g := by
  rw [old_coeff_eq c K K' hu hu' inert hk]
  change (K'.subtract c _).Z g (c.primitive g) = (K.subtract c _).Z g (c.primitive g)
  unfold Kummer.subtract
  rw [c.normalize_Z, c.normalize_Z]
  simp only [Kummer.correction, hk g hg]

include hu hu' inert hk in
theorem old_prepared_value_eq {t : R} (half : t + t = 1) (g : Γ) (hg : c.χ g = 1) :
    (K'.prepare c u' half).value g = (K.prepare c u half).value g :=
  old_subtracted_value_eq (c.symmetrize half) K K' hu hu' inert hk g hg

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.old_coeff_eq
#print axioms ECPoints.Conductor.HaarFinite.old_prepared_value_eq
