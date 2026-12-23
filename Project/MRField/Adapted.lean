import MRField.Signature
import MRField.Adjustment

/-!
# A single choice of global lifting rule for all primes

The S-part of the lift depends only on the finite tuple of residue
readings. A tuple of ones gets the trivial S-part.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place Idele
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
  {S D : Finset (FinPlace K)} {v : FinPlace K}

variable {u : Set Nat.Primes} {ψ : Hecke K} {x : Idele K}

variable {E : Finset (SUnits K u)}

def record (E : Finset (SUnits K u)) (a : Letter n v) (e : E) :=
  symbol a e.val.val

def Fits (S : Finset (FinPlace K)) (n : ℕ) {E : Finset (SUnits K u)}
    (y : E → qbar) (ψ : Hecke K) : Prop :=
  ψ ^ n = 1 ∧ ∀ e : E, ψ (part S (diag e.val.val)) * y e = 1

def reference (S : Finset (FinPlace K)) (n : ℕ) (E : Finset (SUnits K u))
    (y : E → qbar) : Hecke K :=
  if y = 1 then 1 else if h : ∃ ψ, Fits S n y ψ then h.choose else 1

@[simp] theorem reference_one (S : Finset (FinPlace K)) (n : ℕ)
    (E : Finset (SUnits K u)) : reference S n E 1 = 1 := ite_eq_left rfl

theorem reference_fits {y : E → qbar} (h : Fits S n y ψ) :
    Fits S n y (reference S n E y) := by
  by_cases he : y = 1
  · subst y
    rw [reference_one]
    exact ⟨one_pow _,fun _ => one_mul 1⟩
  rw [reference,ite_eq_right he,dite_eq_left (show ∃ φ, Fits S n y φ from ⟨ψ,h⟩)]
  exact Classical.choose_spec _

def Adapted (s : Section S n) (E : Finset (SUnits K u)) : Prop :=
  ∀ (v : FinPlace K), v ∉ S → ∀ (a : Letter n v) (x : Idele K),
    s.lift v a (part S x) = reference S n E (record E a) (part S x)

theorem adapted (hn : n ≠ 0) (hr : Reserve n S u) :
    ∃ (E : Finset (SUnits K u)) (s : Section S n), Adapted s E := by
  obtain ⟨E,hE⟩ := unit_reps K hr.finite hn
  obtain ⟨s⟩ := section_exists hr.regular.good hn
  have h : ∀ (v : FinPlace K) (a : Letter n v), ∃ ψ : Hecke K, v ∉ S →
      (ψ ∈ allowed (insert v S) n ∧ reading v ψ = a.val.val) ∧
      ∀ x, ψ (part S x) = reference S n E (record E a) (part S x) := by
    intro v a
    by_cases hv : v ∈ S
    · exact ⟨1,fun ht => (ht hv).elim⟩
    obtain ⟨hψ,he⟩ := s.ok v hv a
    have hf : Fits S n (record E a) (s.lift v a) :=
      ⟨hψ.1,fun e => symbol_one hr hv hψ he e.val⟩
    have hφ := reference_fits hf
    have hr' (e : SUnits K u) (he' : e ∈ E) :
        s.lift v a (part S (diag e.val)) =
          reference S n E (record E a) (part S (diag e.val)) := by
      let t : E := ⟨e,he'⟩
      have h₁ := hf.2 t
      have hn' : record E a t ≠ 0 :=
        right_ne_zero_of_mul (by rw [h₁]; exact one_ne_zero)
      exact mul_right_cancel₀ hn' (h₁.trans (hφ.2 t).symm)
    obtain ⟨η,hη,hv',eq⟩ := normalize hn hr hψ hφ.1 (same_reps hE hψ.1 hφ.1 hr') hv
    exact ⟨η,fun _ => ⟨⟨hη,hv'.trans he⟩,eq⟩⟩
  choose f hf using h
  exact ⟨E,⟨f,fun v hv a => (hf v a hv).1⟩,fun v hv a => (hf v a hv).2⟩

theorem Adapted.silent {s : Section S n} (hs : Adapted s E)
    (hv : v ∉ S) {a : Letter n v} (ha : ∀ e ∈ E, symbol a e.val = 1) (x : Idele K) :
    s.lift v a (part S x) = 1 := by
  have h : record E a = 1 := funext fun e => ha e.val e.prop
  rw [hs v hv a x,h,reference_one,Hecke.one_apply]

end Ray
end MRField
#print axioms MRField.Ray.adapted
