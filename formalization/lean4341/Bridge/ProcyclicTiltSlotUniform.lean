import Bridge.ProcyclicTiltSlotPairs

/-!
# A coordinate is uniform after testing any event on its complement
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
open Filter Finset
open scoped Topology Classical



open ECPoints.Drift

variable {Ω A B : Type} [Fintype B] (s : Finset Ω) (u : Finset A)
  (e : Ω ≃ ↥u × B) (T : B → Prop) (prior : ∀ x, x ∈ s ↔ T (e x).2)
  (P : Ω → Prop) (Q : A → Prop)
  (reads : ∀ x ∈ s, P x ↔ Q (e x).1.val)

include prior reads in
theorem numerator :
    (s.filter P).card = (u.filter Q).card * Fintype.card {b // T b} := by
  let a : ↥(s.filter P) ≃ {x : ↥u × B // Q x.1.val ∧ T x.2} :=
    e.subtypeEquiv (fun x => by
      rw [mem_filter,← prior]
      exact (and_congr_right (reads x)).trans and_comm)
  let b : {x : ↥u // Q x.val} ≃ ↥(u.filter Q) :=
    { toFun := fun x => ⟨x.val.val,mem_filter.mpr ⟨x.val.property,x.property⟩⟩
      invFun := fun x => ⟨⟨x.val,(mem_filter.mp x.property).1⟩,(mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : ↥(s.filter P) ≃ ↥(u.filter Q) × {b // T b} :=
    (a.trans (Equiv.subtypeProdEquivProd (p := fun y : ↥u => Q y.val) (q := T))).trans (Equiv.prodCongr b (Equiv.refl _))
  rw [← Fintype.card_coe,Fintype.card_congr f,Fintype.card_prod,Fintype.card_coe]

include prior reads in
theorem uniform (pos : s.Nonempty) : rate s P = rate u Q := by
  have den := numerator s u e T prior (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
  simp only [filter_true] at den
  obtain ⟨x,hx⟩ := pos
  have nz : (Fintype.card {b // T b} : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨⟨(e x).2,(prior x).mp hx⟩⟩).ne'
  rw [rate,rate,mass,mass,mass,mass,numerator s u e T prior P Q reads,den,Nat.cast_mul,
    Nat.cast_mul,mul_div_mul_right _ _ nz]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.numerator
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.uniform
