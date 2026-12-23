import MRField.FaceDigits
import MRField.SeenBox
import MRChecks.Raw

/-! # The canonical coefficient attached to the two vertices of a marked face -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1070000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored Submodule
variable {k l p colors : ℕ} [Fact p.Prime] {L R M N G : Type}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {π : R}
open Finset MRChecks.Raw
open scoped Classical
variable {X : Fin k → Type}

def vertex (H : Finset (Fin k)) (z : ∀ i, X i) (w : ∀ i : H, X i.val)
    (S : Finset (Fin k)) (i : Fin k) : X i :=
  if h : i ∈ H then if i ∈ S then w ⟨i,h⟩ else z i else z i

def divide (π : R) (n : ℕ) (x : M) :=
  if h : ∃ w : M, x = π^n • w then h.choose else 0

theorem divide_eq (reg : regular π M) (n : ℕ) (x : M) :
    divide π n (π^n • x) = x := by
  have h : ∃ w : M, π^n • x = π^n • w := ⟨x,rfl⟩
  rw [divide,dite_eq_left h]
  exact reg n h.choose_spec.symm

def coefficient (π : R) (f : (∀ i, X i) → G → M)
    (H : Finset (Fin k)) (z : ∀ i, X i) (w : ∀ i : H, X i.val) (g : G) : M :=
  divide π #H (diff (fun S => f (vertex H z w S)) ∅ H g)

theorem coefficient_eq (reg : regular π M) (f : (∀ i, X i) → G → M)
    (H : Finset (Fin k)) (z : ∀ i, X i) (w : ∀ i : H, X i.val)
    (Y : Finset (Fin k) → G → M) (h : ∀ S ⊆ H, f (vertex H z w S) = Y S)
    (u : G → M) (e : diff Y ∅ H = π^#H • u) : coefficient π f H z w = u := by
  have he : diff (fun S => f (vertex H z w S)) ∅ H = diff Y ∅ H := by
    unfold diff
    apply sum_congr rfl
    intro S hs
    simp only [empty_union,h S (mem_powerset.mp hs)]
  funext g
  unfold coefficient
  rw [he,e,Pi.smul_apply,divide_eq reg]

theorem zero_face (reg : regular π M) (f : (∀ i, X i) → G → M)
    (z : ∀ i, X i) (w : ∀ i : (∅ : Finset (Fin k)), X i.val) :
    coefficient π f ∅ z w = f z := by
  apply coefficient_eq reg f ∅ z w (fun _ => f z)
  · intro S _
    have e : vertex ∅ z w S = z := funext fun i => by simp [vertex]
    rw [e]
  simp [empty_diff]

theorem box_node (z : Sampling.Uniform.Grid X 2) {I H : Finset (Fin k)} (sub : I ⊆ H) :
    vertex H (Arrays.Sequence.node z ∅) (fun i => z i.val 1) I = Arrays.Sequence.node z I := by
  funext i
  by_cases hi : i ∈ I
  · simp [vertex,Arrays.Sequence.node,hi,sub hi]
  simp [vertex,Arrays.Sequence.node,hi]

def word (π : R) (l : ℕ) (x : (∀ i, X i) → G → M) (y : (∀ i, X i) → G → N)
    (H : Finset (Fin k)) (z : ∀ i, X i) (w : ∀ i : H, X i.val) :=
  encode π l (coefficient π x H z w) (coefficient π y H z w)

end MRField.FinitePair
#print axioms MRField.FinitePair.coefficient_eq
#print axioms MRField.FinitePair.zero_face
#print axioms MRField.FinitePair.box_node
