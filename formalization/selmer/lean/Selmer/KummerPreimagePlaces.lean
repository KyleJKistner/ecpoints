import Selmer.KummerPreimage

/-!
# Assembling local Kummer comparisons

A retained place can use a two-term integral Kummer presentation or a
zero positive complex with vanishing local invariants. These data supply
both the comparison of the fibre with the ordinary Selmer subgroup and
the inverse image test used for control of global torsion.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open Filter Boundary ContinuousFibre FibreSubgroup KummerControl

variable {G R S D V : Type*} [Group G] [CommRing R] [CommRing S]
  [AddCommGroup D] [Module R D] [AddCommGroup V] [Module S V]
  {N : G → Filter G} {J : G →* Module.End R D} {L' : G →* Module.End S V}
  {π : R} {m : ℕ} {f : R →+* S}

/-- The presentations, lattices and geometric points may vary by place.
The equation for C is a comparison of the actual positive cochain images. -/
structure Model (X : GlobalTorsion.Sequence f (π ^ m) L' J)
    (C : Positive L' N) (Pinf : Submodule R (H1 J N)) where
  A : Type*
  [geom : AddCommGroup A]
  M : G →* AddMonoid.End A
  E : Embedding J M
  T : Type*
  [lat : AddCommGroup T]
  [modT : Module R T]
  L : G →* Module.End R T
  K : Lattice π L N
  W : Tower π L N M
  Q : Level π m L L'
  identify : ∀ t, W.t m t = E.i (X.i (Q.p t))
  P : Submodule R (H π L N)
  integral : ∀ z : Z π L N, (B π L N).mkQ z ∈ P ↔ ∀ n, Principal M (W.t n ∘ z.val)
  infinite : ∀ b : cycles J N, (boundaries J N).mkQ b ∈ Pinf ↔ Principal M (E.i ∘ b.val)
  Y₀ : Type*
  [add₀ : AddCommGroup Y₀]
  [mod₀ : Module R Y₀]
  Y₁ : Type*
  [add₁ : AddCommGroup Y₁]
  [mod₁ : Module R Y₁]
  F : Presentation P Y₀ Y₁
  U : F.Lift K
  positive : C = U.positive Q

attribute [instance] Model.geom Model.lat Model.modT Model.add₀ Model.mod₀ Model.add₁ Model.mod₁

variable (X : GlobalTorsion.Sequence f (π ^ m) L' J)
  (C : Positive L' N) (Pinf : Submodule R (H1 J N))

/-- Criteria on the separate integral and infinite local conditions. -/
def Certified.{uA,uT,u₀,u₁} : Prop :=
  Nonempty (Model.{_,_,_,_,_,uA,uT,u₀,u₁} X C Pinf) ∨
    (C = Positive.silent L' N ∧ Pinf = ⊥ ∧ ∀ y, (∀ g, J g y = y) → y = 0)

theorem comparisons (h : Certified X C Pinf) :
    AtPlace C ∧ ∀ x, x ∈ LinearMap.range (positiveMap C) ↔ X.mapH N x ∈ Pinf := by
  unfold Certified at h
  rcases h with hM | ⟨rfl,rfl,fixed⟩
  · obtain ⟨W⟩ := hM
    rw [W.positive]
    exact ⟨W.U.atPlace W.Q,W.W.preimage W.Q X W.E W.identify W.integral W.infinite W.U⟩
  · constructor
    · apply AtPlace.silent
      intro x hx
      apply X.injective
      rw [map_zero]
      exact fixed _ (fun g => (X.equivariant g x).symm.trans (congrArg X.i (hx g)))
    · intro x
      rw [silent_image,Submodule.mem_bot,Submodule.mem_bot,← map_zero (X.mapH N)]
      exact (X.mapH_injective fixed).eq_iff.symm

variable {I : Type*} {A : Sites G I} {O : ∀ v, A.D v → Filter (A.D v)}
  (G₀ : Diagram A L' N O)
  (P : ∀ v, Submodule R (H1 (J.comp (A.loc v)) (O v)))

/-- Local hypotheses for the actual specialized diagram. -/
theorem places
    (h : ∀ v, Certified (X.restrict (A.loc v)) (G₀.pos v) (P v)) :
    FibreSubgroup.Local G₀ ∧ X.Preimage G₀ P :=
  ⟨fun v => (comparisons _ _ _ (h v)).1,fun v => (comparisons _ _ _ (h v)).2⟩

end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.comparisons
#print axioms Selmer.KummerPreimage.places
