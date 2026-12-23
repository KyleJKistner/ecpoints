import MRField.QuotientGlobal
import MRField.LiftedImage
import MRField.HighResidual

/-!
# The finite residual subgroup detected on a geometric quotient
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace MRField.Isogeny.Kernel
open SAV MRField Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime] {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
  (N : Isogeny.Kernel (model A φ hc) (D A p a k) l)

abbrev small := N.compare.onPart.ker

instance finite_small : Finite N.small := by
  have := Change.finite_ker A φ hc
  unfold small
  infer_instance

theorem lower : p ^ surviving A φ hc l ∣ Nat.card N.small := by
  have := Change.finite_ker A φ hc
  rw [← surviving_size]
  exact N.compare.residue_dvd

def rank := Nat.log p (Nat.card N.small)

theorem upper : surviving A φ hc l ≤ N.rank := by
  rw [rank,← Nat.log_pow hp.out.one_lt (surviving A φ hc l)]
  have : Nonempty N.small := ⟨⟨0,N.small.zero_mem⟩⟩
  exact Nat.log_mono_right (Nat.le_of_dvd Nat.card_pos N.lower)

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.upper
