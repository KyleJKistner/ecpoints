import MRField.Release.QAProbeTransport

/-! Integral transport to the residual coefficient table on precisely
the subsets of J. A lift off J is immaterial, as are all its higher
digits. The underlying type is the squarefree table used in §6. -/
noncomputable section
set_option autoImplicit false
namespace QAProbe
open MRChecks.Power MRChecks.Action Finset

variable {G R ι U V : Type} [Group G] [CommRing R] [DecidableEq ι]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] {π : R}

structure ModPi (π : R) (U V : Type) [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] where
  red : U →ₗ[R] V
  sur : Function.Surjective red
  kernel : ∀ x, red x = 0 ↔ x ∈ multiples π 1 U

namespace ModPi
variable (C : ModPi π U V)

include C in
theorem killed (v : V) : π • v = 0 := by
  obtain ⟨u,rfl⟩ := C.sur v
  rw [← map_smul,C.kernel]
  exact ⟨u,by rw [pow_one]⟩

theorem stable (L : Module.End R U) {x y : U} (h : C.red x = C.red y) :
    C.red (L x) = C.red (L y) := by
  rw [← sub_eq_zero,← map_sub,C.kernel] at h
  rw [← sub_eq_zero,← map_sub,← map_sub,C.kernel]
  obtain ⟨u,hu⟩ := h
  exact ⟨_,by rw [hu,map_smul]⟩

abbrev Table (J : Finset ι) (V : Type) := ↥J.powerset → V

def project (J : Finset ι) : (Finset ι → U) →+ Table J V :=
  AddMonoidHom.mk' (fun f H => C.red (f H.val)) (by
    intro f h
    funext H
    exact C.red.map_add _ _)

theorem onto (J : Finset ι) : Function.Surjective (C.project J) := by
  intro x
  choose f hf using fun H => C.sur (x H)
  refine ⟨(fun I => if h : I ∈ J.powerset then f ⟨I,h⟩ else 0),?_⟩
  funext I
  change C.red (if h : I.val ∈ J.powerset then f ⟨I.val,h⟩ else 0) = x I
  rw [dite_eq_left I.prop]
  exact hf I

variable (D : GridAction G π ι U) (reg : regular π U)

theorem agree (g : G) (d : List ι) (f h : Finset ι → U)
    (I : Finset ι) (eq : ∀ H ⊆ I, C.red (f H) = C.red (h H)) :
    C.red (D.integral d g f I) = C.red (D.integral d g h I) := by
  induction d generalizing I with
  | nil => exact C.stable (D.base g) (eq I (Finset.Subset.refl _))
  | cons i d ih =>
    by_cases hi : i ∈ I
    · have small := ih (I.erase i) (fun H hH => eq H (hH.trans (erase_subset _ _)))
      change C.red (adjust π _ i (D.integral d g f) I) =
        C.red (adjust π _ i (D.integral d g h) I)
      simp only [adjust,hi,↓reduceIte,map_add,map_smul,ih I eq,small]
    · simpa only [GridAction.integral,act,adjust,hi,↓reduceIte] using ih I eq

theorem polynomial (J : Finset ι) :
    Transport (D.whole reg J.toList) (C.project J) where
  sur := C.onto J
  stable g x y h := by
    funext I
    refine C.agree D g J.toList x y I.val ?_
    intro H hH
    exact congrFun h ⟨H,mem_powerset.mpr (hH.trans (mem_powerset.mp I.prop))⟩

theorem old_action (J : Finset ι) (g : G) (f : Finset ι → U) (H : ↥J.powerset) :
    letI := (C.polynomial D reg J).action
    (g • C.project J f) H = act 0 (D.a g) J.toList (fun I => C.red (D.base g (f I))) H.val := by
  let _ := (C.polynomial D reg J).action
  rw [(C.polynomial D reg J).apply]
  exact reduction π (D.a g) J.toList C.red C.killed _ H.val

end ModPi
end QAProbe

#print axioms QAProbe.ModPi.killed
#print axioms QAProbe.ModPi.onto
#print axioms QAProbe.ModPi.agree
#print axioms QAProbe.ModPi.polynomial
#print axioms QAProbe.ModPi.old_action
