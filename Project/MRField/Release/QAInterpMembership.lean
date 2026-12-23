import MRField.Release.QAInterpScaled

/-! The scale test can be made on the unnormalized differences
themselves. It is independent of all polynomial choices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace QAInterp.Scaled
open MRChecks.Power MRChecks.Interpolation MRChecks.Raw Finset
open scoped Classical

variable {R T V P G ι : Type} [CommRing R] [AddCommGroup T] [Module R T]
    [AddCommGroup V] [Module R V] [AddCommGroup P] [Module R P]
    [DecidableEq ι] (π : R) (h : ℕ) (f : T →ₗ[R] V) (inc : P →ₗ[R] V)
    (X : Finset ι → G → T) (D : Finset ι)

def Fits := ∀ g : G, ∀ H ⊂ D, ∃ p : P, f (diff X ∅ H g) = π^(#H+h) • inc p

variable (reg : regular π V) (raw : G → Finset ι → T)
    (read : ∀ g, ∀ H ⊂ D, eval π (raw g) H = X H g)

include reg read in
theorem fits_iff :
    Fits π h f inc X D ↔ ∀ g, ∀ H ⊂ D, ∃ z : P, f (raw g H) = π^h • inc z := by
  have he (g : G) (H : Finset ι) (hh : H ⊂ D) :
      f (diff X ∅ H g) = π^#H • f (raw g H) := by
    rw [recover_raw π X D raw read H hh,Pi.smul_apply,map_smul]
  constructor
  · intro ok g H hh
    obtain ⟨z,hz⟩ := ok g H hh
    rw [he g H hh,pow_add,mul_smul] at hz
    exact ⟨z,reg _ hz⟩
  intro ok g H hh
  obtain ⟨z,hz⟩ := ok g H hh
  exact ⟨z,by rw [he g H hh,hz,pow_add,mul_smul]⟩

include reg read in
theorem lift_raw (missing : ∀ g, raw g D = 0) (ok : Fits π h f inc X D) :
    ∃ z : G → Finset ι → P, (∀ g, z g D = 0) ∧
      (∀ g, ∀ H ⊆ D, f (raw g H) = π^h • inc (z g H)) ∧
      (∀ g, ∀ H ⊂ D, f (X H g) = π^h • inc (eval π (z g) H)) ∧
      (∀ g H, ¬ H ⊆ D → z g H = 0) := by
  obtain ⟨z,top,he,away⟩ := choose f inc D raw h π missing
    ((fits_iff π h f inc X D reg raw read).mp ok)
  refine ⟨z,top,he,?_,away⟩
  intro g H hh
  rw [← read g H hh]
  exact evaluation f inc D raw z he g H (Finset.ssubset_iff_subset_ne.mp hh).1

theorem identity (reg : regular π T) (X : Finset ι → G → T) (D : Finset ι)
    (raw : G → Finset ι → T) (read : ∀ g, ∀ H ⊂ D, eval π (raw g) H = X H g) :
    Fits π 0 (LinearMap.id : T →ₗ[R] T) LinearMap.id X D := by
  apply (fits_iff π 0 _ _ X D reg raw read).mpr
  exact fun g H _ => ⟨raw g H,by simp⟩

end QAInterp.Scaled
#print axioms QAInterp.Scaled.fits_iff
#print axioms QAInterp.Scaled.lift_raw
#print axioms QAInterp.Scaled.identity
