import MRField.Release.QAProbeTrace

/-! A total rule for the divided coefficient on a closed face. It takes
zero on a nondivisible input. Every finite digit of the rule, including
the default, only uses finitely many digits of the vertices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAProbe
open MRChecks.Power MRChecks.Raw MRChecks.Interpolation
open MRField MRField.Orbit QAInterp
open Finset Filter
open scoped Classical

variable {ι : Type} [DecidableEq ι]

/-- Recovering the unnormalized coefficient from just the evaluations on
subsets. The opposite identity is Raw.reconstruct. -/
theorem diff_of_eval {R T : Type} [CommRing R] [AddCommGroup T] [Module R T] (π : R)
    (X : Finset ι → T) (H : Finset ι) :
    diff (eval π X) ∅ H = π^#H • X H := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    have h := reconstruct (eval π X) ∅ H (by simp)
    rw [empty_union] at h
    have hh := mem_powerset.mpr (Finset.Subset.refl H)
    unfold eval at h
    rw [← add_sum_erase _ _ hh, ← add_sum_erase H.powerset (fun S => π^#S • X S) hh] at h
    have he : ∑ S ∈ H.powerset.erase H, diff (eval π X) ∅ S =
        ∑ S ∈ H.powerset.erase H, π^#S • X S := by
      apply sum_congr rfl
      intro S hs
      exact ih S (Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_erase.mp hs).2,(mem_erase.mp hs).1⟩)
    exact add_right_cancel (h.trans (congrArg (_ + ·) he.symm))

variable {M : Type} [AddCommGroup M] {p t : ℕ} [Fact p.Prime]

def unscale (r : ℕ) (x : Tate p t M) : Tate p t M :=
  if h : x ∈ multiples (Coeff.pi p t) r (Tate p t M) then
    Classical.choose (show ∃ y, x = Coeff.pi p t ^ r • y from h)
  else 0

theorem unscale_eq (r : ℕ) (x : Tate p t M) (h : x ∈ multiples (Coeff.pi p t) r (Tate p t M)) :
    Coeff.pi p t ^ r • unscale r x = x := by
  rw [unscale,dite_eq_left h]
  exact (Classical.choose_spec (show ∃ y, x = Coeff.pi p t ^ r • y from h)).symm

theorem unscale_mul (r : ℕ) (x : Tate p t M) : unscale r (Coeff.pi p t ^ r • x) = x :=
  regular_tate p t M r (unscale_eq _ _ ⟨x,rfl⟩)

theorem unscale_congr (r n : ℕ) (x y : Tate p t M) (h : x.val (r+n) = y.val (r+n)) :
    (unscale r x).val n = (unscale r y).val n := by
  let π := Coeff.pi p t
  let L := multiples π r (Tate p t M)
  have hd := (value_zero (x-y) (r+n)).mp (sub_eq_zero.mpr h)
  have he : x-y ∈ L := weaken π (Nat.le_add_right r n) hd
  have iff : x ∈ L ↔ y ∈ L :=
    ⟨fun hx => by simpa only [sub_sub_cancel] using L.sub_mem hx he,
     fun hy => by simpa only [sub_add_cancel] using L.add_mem he hy⟩
  by_cases hx : x ∈ L
  · have hy := iff.mp hx
    apply sub_eq_zero.mp
    apply (value_zero (unscale r x - unscale r y) n).mpr
    obtain ⟨z,hz⟩ := hd
    refine ⟨z,regular_tate p t M r ?_⟩
    dsimp only
    rw [smul_sub,unscale_eq r _ hx,unscale_eq r _ hy,hz,pow_add (Coeff.pi p t),mul_smul]
  have hy := mt iff.mpr hx
  rw [unscale,unscale,dite_eq_right hx,dite_eq_right hy]

def divided (X : Finset ι → Tate p t M) (H : Finset ι) :=
  unscale #H (diff X ∅ H)

theorem divided_eq (X Y : Finset ι → Tate p t M) (H : Finset ι)
    (h : ∀ S ⊆ H, X S = eval (Coeff.pi p t) Y S) : divided X H = Y H := by
  have e : diff X ∅ H = diff (eval (Coeff.pi p t) Y) ∅ H := by
    unfold diff
    refine sum_congr rfl fun S hs => ?_
    rw [empty_union,h S (mem_powerset.mp hs)]
  rw [divided,e,diff_of_eval,unscale_mul]

theorem divided_congr (X Y : Finset ι → Tate p t M) (H : Finset ι) (n : ℕ)
    (h : ∀ S ⊆ H, (X S).val (#H+n) = (Y S).val (#H+n)) :
    (divided X H).val n = (divided Y H).val n := by
  apply unscale_congr
  apply sub_eq_zero.mp
  apply (value_zero (diff X ∅ H - diff Y ∅ H) (#H+n)).mpr
  have e : diff X ∅ H - diff Y ∅ H = diff (X-Y) ∅ H := by
    simp only [diff,Pi.sub_apply,smul_sub,sum_sub_distrib]
  rw [e]
  apply preserves
  intro S hs
  rw [empty_union]
  exact (value_zero (X S - Y S) _).mp (sub_eq_zero.mpr (h S hs))

theorem divided_zero (X : Finset ι → Tate p t M) (H : Finset ι)
    (h : ∀ S ⊆ H, X S = 0) : divided X H = 0 :=
  divided_eq X 0 H fun S hs => by simp [eval,h S hs]

theorem divided_level {G : Type} [TopologicalSpace G] (X : G → Finset ι → Tate p t M)
    (H : Finset ι) (n : ℕ)
    (h : ∀ S ⊆ H, IsLocallyConstant (fun g => (X g S).val (#H+n))) :
    IsLocallyConstant fun g => (divided (X g) H).val n := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [eventually_all.mpr (fun S : ↥H.powerset =>
    (h S.val (mem_powerset.mp S.prop)).eventually_eq g)] with y hy
  exact divided_congr _ _ H n fun S hs => hy ⟨S,mem_powerset.mpr hs⟩

end QAProbe
#print axioms QAProbe.diff_of_eval
#print axioms QAProbe.unscale_eq
#print axioms QAProbe.unscale_mul
#print axioms QAProbe.unscale_congr
#print axioms QAProbe.divided_eq
#print axioms QAProbe.divided_congr
#print axioms QAProbe.divided_zero
#print axioms QAProbe.divided_level
