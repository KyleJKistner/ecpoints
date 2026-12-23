import MRField.Release.QACornerDescent

/-!
# Old ramification uses only the face omitting z

In particular the proper vertices involving z may ramify at a test place.
The retained precision need only be |J|+1 on the old face.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace QACorner
open Finset MRChecks MRChecks.Power MRChecks.Interpolation MRChecks.Expansion
open OAI.NumberTheory.Transcendence Arith Arith.Local MRField.Arch
variable {ι R G U V T : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U]
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J G U} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] (X : Levels F s V T)

/-- On the anchor inertia the old values may have a nonzero common
part. Only its first digit has to vanish. -/
def Facets.OldSilent (F : Facets π z J G U) (u : G) :=
  ∃ c ∈ multiples π 1 U, ∀ I ⊆ J,
    eval π (F.raw u) I - c ∈ multiples π (#J+1) U

theorem Facets.OldSilent.of_zero {u : G}
    (h : ∀ I ⊆ J, eval π (F.raw u) I ∈ multiples π (#J+1) U) : F.OldSilent u :=
  ⟨0,Submodule.zero_mem _,fun I hi => by rw [sub_zero]; exact h I hi⟩

theorem eval_constant (π : R) (c : U) (I : Finset ι) :
    eval π (fun H => if H = ∅ then c else 0) I = c := by
  rw [eval,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp
  · intro H _ e
    rw [ite_eq_right e,smul_zero]

/-- A translation-invariant variant for comparing different boxes with
the same old face, even if choices of integral representatives differ. -/
theorem Levels.old_congr (f : Finset ι → U)
    (h : ∀ I ⊆ J, eval π f I ∈ multiples π (#J+1) U)
    {I : Finset ι} (hi : I ⊆ J) : X.red (f I) = 0 := by
  let L := multiples π (#J+1) U
  have low := Interpolation.proper π L f I
    (fun _ h' => h _ ((Finset.ssubset_iff_subset_ne.mp h').1.trans hi))
  have cnt : π^#I • f I ∈ L := by
    simpa only [sub_sub_cancel] using L.sub_mem (h _ hi) low
  have t := Power.final_digit π F.regular
    (Power.weaken π (Nat.succ_le_succ (card_le_card hi)) cnt)
  obtain ⟨w,e⟩ := t
  rw [e,pow_one,X.red_pi]

theorem Levels.old_zero {u : G} (h : F.OldSilent u) : X.oldVector u = 0 := by
  obtain ⟨c,⟨w,ew⟩,hc⟩ := h
  let a := fun I : Finset ι => if I = ∅ then c else 0
  let f := fun I => F.raw u I - a I
  have low (I) (hi : I ⊆ J) : eval π f I ∈ multiples π (#J+1) U := by
    have e : eval π f I = eval π (F.raw u) I - eval π a I := by
      simp only [eval,f,smul_sub,sum_sub_distrib]
    rw [e,show eval π a I = c from eval_constant _ _ _]
    exact hc _ hi
  apply Poly.ext
  intro I hi
  change Poly.read J I (Poly.pack J (X.red ∘ F.raw u)) = _
  rw [Poly.coeff _ hi,map_zero,Function.comp_apply]
  have e : X.red (F.raw u I) = X.red (a I) :=
    sub_eq_zero.mp ((map_sub X.red _ _).symm.trans (X.old_congr f low hi))
  rw [e]
  unfold a
  split
  · rw [ew,pow_one,X.red_pi]
  · exact map_zero _

theorem Levels.same_old (D : Facets π z J G U) (Y : Levels D s V T) (same : X.red = Y.red)
    (g : G) (h : ∀ I ⊆ J, eval π (F.raw g) I - eval π (D.raw g) I ∈ multiples π (#J+1) U) :
    X.oldVector g = Y.oldVector g := by
  let f := fun I => F.raw g I - D.raw g I
  have low (I) (hi : I ⊆ J) : eval π f I ∈ multiples π (#J+1) U := by
    simpa only [eval,f,smul_sub,sum_sub_distrib] using h I hi
  apply Poly.ext
  intro I hi
  change Poly.read J I (Poly.pack J (X.red ∘ F.raw g)) =
    Poly.read J I (Poly.pack J (Y.red ∘ D.raw g))
  rw [Poly.coeff _ hi,Poly.coeff _ hi,← same]
  exact sub_eq_zero.mp ((map_sub X.red _ _).symm.trans (X.old_congr f low hi))

section Field
variable {k : Type} [Field k] [NumberField k] (S : Set (FinPlace (number k)))
local notation "K" => number k

def UnramifiedOld (F : Facets π z J (SAV.GK k) U) :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] (e : qbar →+* Qpbar ℓ), finPlace K e ∉ S →
    ∀ u : localGal K e, u.val ∈ inertia ℓ → F.OldSilent (localMap (k := k) e u)

variable {D : Facets π z J (SAV.GK k) U} [DistribMulAction (SAV.GK k) V]
    [DistribMulAction (SAV.GK k) T] (Y : Levels D s V T)

theorem quiet_old (a : UnramifiedOld S D) : Quiet S Y.oldVector :=
  fun {_} _ e v u h => Y.old_zero (a e v u h)

theorem descend_old (l : D.continuous) (a : UnramifiedOld S D) : Descends S Y.oldVector := by
  let ax := Y.oldAction
  exact descend S (crossed Y.box) (Y.old_continuous l) (quiet_old S Y a)
end Field
end QACorner
#print axioms QACorner.Levels.old_zero
#print axioms QACorner.Levels.same_old
#print axioms QACorner.quiet_old
#print axioms QACorner.descend_old
