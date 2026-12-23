import MRChecks.OldTerms
import MRChecks.Power

/-!
# Local inputs before choosing a lift

The chart at a varying pair is specified by its proper faces. First use
the chart to put the formal value in the local condition at lower
precision. After the global correction, use the very same chart for
the two-cochain comparison at upper precision.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Charts
open Finset MRChecks.Sites MRChecks.Power MRChecks.Faces MRChecks.Interpolation

variable {ι R M N A Z : Type} [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup A] [Module R A] [AddCommGroup Z] [Module R Z]

inductive Cell (π : R) (z : ι) (J : Finset ι) (B : M →ₗ[R] N →ₗ[R] A)
    (P : Submodule R M) (Q : Submodule R N)
    (X : Finset ι → M) (Y : Finset ι → N) (b : M →ₗ[R] N →ₗ[R] Z) (obs : Finset ι → Z) : A → Prop where
  | old (i : ι) (hi : i ∈ J) (L : Submodule R M) (K : Submodule R N)
      (e : M →ₗ[R] N →ₗ[R] A) (lastE : Last π e)
      (d : M →ₗ[R] N →ₗ[R] Z) (lb : Last π b) (ld : Last π d)
      (unpack : ∀ H ⊆ J, obs H = OldTerms.product b X Y H + OldTerms.twist d X Y i H)
      (l : Chart π L P X i (insert z (J.erase i)))
      (k : Chart π K Q Y i (insert z (J.erase i)))
      (high : Orth B P Q) (low : Orth (digit π (#J) B) L K) (last : Last π (digit π (#J) B)) :
      Cell π z J B P Q X Y b obs (main (digit π (#J) B) X Y z J + extra e X Y z i J)
  | test (L : Submodule R M) (K : Submodule R N)
      (l : Chart π L P X z J) (k : Chart π K Q Y z J)
      (high : Orth B P Q) (low : Orth (digit π (#J) B) L K) (last : Last π (digit π (#J) B))
      (norm : TestPrime π X Y z J)
      (lb : Last π b) (unpack : ∀ H ⊆ J, obs H = OldTerms.product b X Y H) :
      Cell π z J B P Q X Y b obs (main (digit π (#J) B) X Y z J)
  | same (m : ∀ H ⊂ insert z J, eval π X H ∈ P) (n : ∀ H ⊂ insert z J, eval π Y H ∈ Q)
      (ort : Orth B P Q) (ob : Orth b P Q)
      (unpack : ∀ H ⊆ J, obs H = OldTerms.product b X Y H) :
      Cell π z J B P Q X Y b obs (main (digit π (#J) B) X Y z J)

variable {π : R} {z : ι} {J : Finset ι} {B : M →ₗ[R] N →ₗ[R] A}
    {L P : Submodule R M} {Q : Submodule R N}
    {X : Finset ι → M} {Y : Finset ι → N} {a : A} {b : M →ₗ[R] N →ₗ[R] Z} {obs : Finset ι → Z}

theorem moving (l : Chart π L P X z J) :
    eval π X (insert z J) ∈ P ⊔ multiples π (#J) M := by
  have h := Faces.error l 0 P.zero_mem
  rw [sub_zero] at h
  exact Submodule.mem_sup.mpr ⟨_,h,_,⟨X J,rfl⟩,sub_add_cancel _ _⟩

theorem constant_place (l : Sat π P) (tx : X (insert z J) = 0)
    (m : ∀ H ⊂ insert z J, eval π X H ∈ P) :
    eval π X (insert z J) ∈ P ⊔ multiples π (#J) M := by
  apply Submodule.mem_sup_left
  exact P.sum_mem (fun _ h => P.smul_mem _ (fixed_coeff l tx m _ (mem_powerset.mp h)))

theorem low (c : Cell π z J B P Q X Y b obs a) (hz : z ∉ J)
    (sx : Sat π P) (sy : Sat π Q) (tx : X (insert z J) = 0) (ty : Y (insert z J) = 0) :
    eval π X (insert z J) ∈ P ⊔ multiples π (#J) M ∧
    eval π Y (insert z J) ∈ Q ⊔ multiples π (#J) N := by
  cases c with
  | old i hi L K e lastE d lb ld unpack l k high low last =>
    have h := And.intro (moving l) (moving k)
    rw [insert_comm i z,insert_erase hi,card_insert_of_notMem (notMem_mono (erase_subset i J) hz),
      card_erase_add_one hi] at h
    exact h
  | test L K l k high low last norm lb unpack => exact ⟨moving l,moving k⟩
  | same m n ort ob unpack => exact ⟨constant_place sx tx m,constant_place sy ty n⟩

theorem compare (c : Cell π z J B P Q X Y b obs a) (hz : z ∉ J)
    (sx : Sat π P) (sy : Sat π Q) (tx : X (insert z J) = 0) (ty : Y (insert z J) = 0)
    {x : M} {y : N} (hx : x ∈ P) (hy : y ∈ Q)
    (close : ∃ w, y - eval π Y (insert z J) = π^2 • w) :
    Comparison ι R M N A π z J (B (eval π X (insert z J) - x) y) a := by
  cases c with
  | old i hi L K e lastE d lb ld unpack l k high low last =>
    have size : #(insert z (J.erase i)) = #J := by
      rw [card_insert_of_notMem (notMem_mono (erase_subset i J) hz),card_erase_add_one hi]
    rw [← size] at low last
    exact .old B e L P K Q X Y x y i hz hi lastE
      ⟨l,k,hx,hy,by rw [insert_comm i z,insert_erase hi]; exact close,high,low,last⟩
  | test L K l k high low last norm lb unpack =>
    exact .test B L P K Q X Y x y ⟨l,k,hx,hy,close,high,low,last⟩ norm
  | same m n ort ob unpack => exact .same B P Q X Y x y sx sy tx ty m n hx hy ort


theorem old_zero (c : Cell π z J B P Q X Y b obs a) (hz : z ∉ J)
    (sx : Sat π P) (sy : Sat π Q) (tx : X (insert z J) = 0) (ty : Y (insert z J) = 0)
    (H : Finset ι) (sub : H ⊆ J) : obs H = 0 := by
  cases c with
  | old i hi L K e lastE d lb ld unpack l k high low last =>
    rw [unpack H sub]
    exact OldTerms.ordinary hz l k lb ld sub
  | test L K l k high low last norm lb unpack =>
    rw [unpack H sub]
    exact OldTerms.distinguished l k lb sub
  | same m n ort ob unpack =>
    rw [unpack H sub]
    exact OldTerms.fixed sx sy tx ty m n ob sub

end MRChecks.Charts
#print axioms MRChecks.Charts.old_zero
#print axioms MRChecks.Charts.low
#print axioms MRChecks.Charts.compare
