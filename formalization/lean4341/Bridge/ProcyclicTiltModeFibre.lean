import Bridge.ProcyclicPrimeCount

/-!
# Count an attained event after pushing to a smaller quotient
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

/-- The cardinality formula is valid whenever the event is contained in
the actual image. Surjectivity to all of the codomain would be too strong. -/
theorem card_event (l : C →* B) (P : B → Prop) (Q : C → Prop)
    (lift : ∀ b, P b → b ∈ l.range) (pull : ∀ x, P (l x) ↔ Q x) :
    Nat.card {x // Q x} = Nat.card {b // P b} * Nat.card l.ker := by
  choose s hs using (show ∀ b : {x // P x}, ∃ x, l x = b.val from
    fun b => lift b.val b.property)
  let e : {x // P x} × l.ker → {x // Q x} := fun p =>
    ⟨s p.1 * p.2.val, (pull _).mp (by
      rw [map_mul,hs,MonoidHom.mem_ker.mp p.2.property,mul_one]
      exact p.1.property)⟩
  rw [← Nat.card_prod]
  symm
  apply Nat.card_congr (Equiv.ofBijective e ?_)
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ h
    have eq : s a * x.val = s b * y.val := congrArg Subtype.val h
    have v := congrArg l eq
    rw [map_mul,map_mul,hs,hs,MonoidHom.mem_ker.mp x.property,
      MonoidHom.mem_ker.mp y.property,mul_one,mul_one] at v
    have : a = b := Subtype.ext v
    subst b
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel eq))
  · intro x
    let a : {x // P x} := ⟨l x.val,(pull x.val).mpr x.property⟩
    have hy : (s a)⁻¹ * x.val ∈ l.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hs]
      exact inv_mul_cancel _
    exact ⟨(a,⟨_,hy⟩),Subtype.ext (mul_inv_cancel_left _ _)⟩

theorem event_portion [Finite B] [Finite C] [Finite A]
    (l : C →* B) (π : B →* A) (sur : Function.Surjective π) (im : l.range = π.ker)
    (P : B → Prop) (Q : C → Prop)
    (level : ∀ b, P b → π b = 1) (pull : ∀ x, P (l x) ↔ Q x) :
    portionOf P = portionOf Q / (Nat.card A : ℝ) := by
  have e : Nat.card C = Nat.card l.ker * Nat.card π.ker := by
    simpa only [Subgroup.index_ker,im] using l.ker.card_mul_index.symm
  have f : Nat.card B = Nat.card π.ker * Nat.card A := by
    simpa only [Subgroup.index_ker,MonoidHom.range_eq_top.mpr sur,Subgroup.card_top]
      using π.ker.card_mul_index.symm
  have c := card_event l P Q (fun b hb => by
    rw [im,MonoidHom.mem_ker]
    exact level b hb) pull
  have nz : (Nat.card l.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [portionOf,portionOf,c,e,f,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  rw [← div_div, ← div_div, mul_div_cancel_right₀ _ nz]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.card_event
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.event_portion
