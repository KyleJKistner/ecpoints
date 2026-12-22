import Bridge.ProcyclicTiltModeFibre

/-!
# The absolute event and its relative mass on an arbitrarily larger marked image
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes
open Filter Finset
open scoped Topology Classical



open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
variable {A B C H : Type*} [Group A] [Group B] [Group C] [Group H]

def liftEvent (r : H →* B) (P : H → Prop) (b : B) : Prop :=
  ∃ x, r x = b ∧ P x

theorem liftEvent_stable (r : H →* B) (sur : Function.Surjective r) (P : H → Prop)
    (stable : Stable P) : Stable (liftEvent r P) := by
  intro x b
  obtain ⟨y,rfl⟩ := sur b
  constructor
  · rintro ⟨w,hw,ok⟩
    refine ⟨y⁻¹⁻¹ * w * y⁻¹,?_,(stable w y⁻¹).mpr ok⟩
    rw [inv_inv,map_mul,map_mul,map_inv,hw]
    group
  · rintro ⟨w,rfl,ok⟩
    exact ⟨_,by rw [map_mul,map_mul,map_inv],(stable w y).mpr ok⟩

theorem liftEvent_iff (r : H →* B) (P : H → Prop)
    (desc : ∀ g h, r g = r h → (P g ↔ P h)) (x : H) :
    liftEvent r P (r x) ↔ P x := by
  refine ⟨?_,fun h => ⟨x,rfl,h⟩⟩
  rintro ⟨y,e,h⟩
  exact (desc y x e).mp h

theorem relative_portion [Finite A] [Finite B] [Finite C]
    (χ : H →* A) (hχ : Function.Surjective χ) (r : H →* B) (hr : Function.Surjective r)
    (f : χ.ker →* C) (hf : Function.Surjective f) (below : r.ker ≤ χ.ker)
    (above : ∀ x : χ.ker, f x = 1 → r x.val = 1)
    (P : B → Prop) (Q : C → Prop) (fixes : ∀ g, P (r g) → χ g = 1)
    (matches' : ∀ x : χ.ker, P (r x.val) ↔ Q (f x)) :
    portionOf P = portionOf Q / (Nat.card A : ℝ) := by
  let π := r.liftOfSurjective hr ⟨χ,below⟩
  have eπ (x : H) : π (r x) = χ x :=
    r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hr) ⟨χ,below⟩ x
  let s := r.comp χ.ker.subtype
  have he : f.ker ≤ s.ker := fun x hx => MonoidHom.mem_ker.mpr (above x (MonoidHom.mem_ker.mp hx))
  let l := f.liftOfSurjective hf ⟨s,he⟩
  have el (x : χ.ker) : l (f x) = r x.val :=
    f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf) ⟨s,he⟩ x
  refine event_portion l π ?_ ?_ P Q ?_ ?_
  · intro a
    obtain ⟨x,rfl⟩ := hχ a
    exact ⟨r x,eπ x⟩
  · ext b
    constructor
    · rintro ⟨c,rfl⟩
      obtain ⟨x,rfl⟩ := hf c
      rw [MonoidHom.mem_ker,el,eπ]
      exact MonoidHom.mem_ker.mp x.property
    · obtain ⟨x,rfl⟩ := hr b
      rw [MonoidHom.mem_ker,eπ]
      exact fun ha => ⟨_,el ⟨x,MonoidHom.mem_ker.mpr ha⟩⟩
  · intro b
    obtain ⟨x,rfl⟩ := hr b
    rw [eπ]
    exact fixes x
  · intro c
    obtain ⟨x,rfl⟩ := hf c
    rw [el]
    exact matches' x

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.liftEvent_stable
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.liftEvent_iff
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.relative_portion
