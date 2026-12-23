import MRField.Release.QACornerCore

/-! Omitted inertia at finite precision. The whole formal upper
evaluation and the first derivative are insensitive to right translation
by such inertia, even without a crossed law at the missing corner. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace QACorner
open Finset MRChecks MRChecks.Power MRChecks.Interpolation MRChecks.Expansion
open MRChecks.Cochains
variable {ι R G U V T : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U]
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J G U} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] (X : Levels F s V T)

def Facets.Silent (F : Facets π z J G U) (u : G) :=
  ∀ I ⊂ insert z J, eval π (F.raw u) I ∈ multiples π (#J+2) U

def Facets.Agree (F : Facets π z J G U) (g t : G) :=
  ∀ I ⊂ insert z J, eval π (F.raw g) I - eval π (F.raw t) I ∈ multiples π (#J+2) U

/-- Only vanishing at the available upper level is used. -/
theorem Facets.Silent.translate {u : G} (hu : F.Silent u) (g : G) : F.Agree (g*u) g := by
  intro I hi
  let L := multiples π (#J+2) U
  obtain ⟨w,hw⟩ := hu I hi
  have lin : F.base g (eval π (F.raw u) I) ∈ L := by
    rw [hw,map_smul]
    exact ⟨_,rfl⟩
  have d := L.sub_mem (L.smul_mem (Action.factor π (F.a g) I (z::J.toList)) lin)
    (F.proper g u I hi)
  rwa [← sub_sub,sub_sub_cancel] at d

theorem coeff_power {A : Finset ι} (f : Finset ι → U)
    (full : f (insert z J) = 0)
    (h : ∀ I ⊂ insert z J, eval π f I ∈ multiples π (#J+2) U)
    (ha : A ⊆ insert z J) : π^#A • f A ∈ multiples π (#J+2) U := by
  by_cases e : A = insert z J
  · rw [e,full,smul_zero]
    exact Submodule.zero_mem _
  let L := multiples π (#J+2) U
  have sub := Finset.ssubset_iff_subset_ne.mpr ⟨ha,e⟩
  have lower := Interpolation.proper π L f A
    (fun _ h' => h _ (Finset.ssubset_of_ssubset_of_subset h' ha))
  simpa only [sub_sub_cancel] using L.sub_mem (h A sub) lower

namespace Levels

theorem invisible (f : Finset ι → U) (full : f (insert z J) = 0)
    (h : ∀ I ⊂ insert z J, eval π f I ∈ multiples π (#J+2) U)
    {A : Finset ι} (ha : A ⊆ insert z J) : X.red (f A) = 0 := by
  have l := card_le_card ha
  rw [card_insert_of_notMem F.out] at l
  have h' := Power.final_digit π F.regular (n := #A)
    (Power.weaken π (by omega : #A+1 ≤ #J+2) (coeff_power f full h ha))
  obtain ⟨w,e⟩ := h'
  rw [e,pow_one,X.red_pi]

theorem silent_old {u : G} (hu : F.Silent u) : X.oldVector u = 0 := by
  apply Poly.ext
  intro A ha
  change Poly.read J A (Poly.pack J (X.red ∘ F.raw u)) = _
  rw [Poly.coeff _ ha,map_zero]
  exact X.invisible (F.raw u) (F.missing u) hu (ha.trans (subset_insert _ _))

theorem agreement {g t : G} (e : F.Agree g t) :
    X.hi (total F g) = X.hi (total F t) ∧ X.derivativeVector g = X.derivativeVector t := by
  let f := fun I => F.raw g I - F.raw t I
  have zf : f (insert z J) = 0 := by simp only [f,F.missing,sub_self]
  have ev (I) : eval π f I = eval π (F.raw g) I - eval π (F.raw t) I := by
    simp only [eval,f,smul_sub,sum_sub_distrib]
  have low (I) (hi : I ⊂ insert z J) : eval π f I ∈ multiples π (#J+2) U := by
    rw [ev]
    exact e I hi
  constructor
  · have ht := Interpolation.proper π (multiples π (#J+2) U) f (insert z J) low
    rw [zf,smul_zero,sub_zero,ev] at ht
    exact sub_eq_zero.mp ((map_sub X.hi _ _).symm.trans (X.kills _ ht))
  apply Poly.ext
  intro I hi
  change Poly.read J I (Poly.pack J (X.red ∘ Action.part z (F.raw g))) =
    Poly.read J I (Poly.pack J (X.red ∘ Action.part z (F.raw t)))
  rw [Poly.coeff _ hi,Poly.coeff _ hi]
  exact sub_eq_zero.mp ((map_sub X.red _ _).symm.trans
    (X.invisible f zf low (Finset.insert_subset_insert z hi)))

theorem right_old {g t : G} (h : F.Silent (g⁻¹*t)) : X.oldVector t = X.oldVector g := by
  let ax := X.oldAction
  have c : Crossed X.oldVector := crossed X.box
  have e := c g (g⁻¹*t)
  rw [mul_inv_cancel_left,X.silent_old h,smul_zero,add_zero] at e
  exact e

theorem right_formal {g t : G} (h : F.Silent (g⁻¹*t)) :
    X.hi (total F t) = X.hi (total F g) ∧ X.derivativeVector t = X.derivativeVector g := by
  have e := h.translate g
  rw [mul_inv_cancel_left] at e
  exact X.agreement e

end Levels
end QACorner
#print axioms QACorner.Facets.Silent.translate
#print axioms QACorner.Levels.silent_old
#print axioms QACorner.Levels.right_old
#print axioms QACorner.Levels.right_formal
