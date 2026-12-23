import MRField.PhaseWeight
import MRField.PhaseTest

/-!
# A change in one reading on a joint group fiber

The only translation required by the trial is a shift at the
distinguished corner fixing the readings at the other corners.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open Finset Function MRChecks MRChecks.Box
open MRField.Sampling.Uniform MRField.Sites
open scoped BigOperators Classical
variable {I : Type} [DecidableEq I] [Fintype I]
  {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {M : ℕ}

open Arrays MRChecks.Tags MRChecks.Relabel
variable {x u : Vertex I} {S : Finset (Tag I)}

variable {p : ℕ} [Fact p.Prime] {G : Type} {J : Finset I}

structure Shifts (J : Finset I) (v : G → Finset I → ZMod p) : Prop where
  translate : ∀ a : ZMod p, ∃ e : G ≃ G, ∀ g,
    v (e g) ∅ = v g ∅ + a ∧
      ∀ H ∈ J.powerset, H ≠ ∅ → v (e g) H = v g H

def uniformScore (J : Finset I) (P : Finset I → Prop) (v : Finset I → ZMod p) :=
  (∏ H ∈ J.powerset, flag (P H)) *
    ∏ H ∈ J.powerset.erase ∅, centered 0 (v H)

omit [Fintype I] in
theorem score_congr {P Q : Finset I → Prop} {v v' : Finset I → ZMod p}
    (h : ∀ H ∈ J.powerset, P H ↔ Q H)
    (hv : ∀ H ∈ J.powerset, H ≠ ∅ → v H = v' H) :
    uniformScore J P v = uniformScore J Q v' := by
  unfold uniformScore
  congr 1
  · exact prod_congr rfl fun H hh => congrArg flag (propext (h H hh))
  exact prod_congr rfl fun H hh =>
    congrArg (centered 0) (hv H (mem_erase.mp hh).2 (mem_erase.mp hh).1)

variable {v : G → Finset I → ZMod p}

def Shifts.law [Fintype G] (h : Shifts J v) (P : Finset I → Prop) :
    MRChecks.Sampling.Law p where
  Ω := G
  label g := v g ∅
  prob _ := 1 / (Fintype.card G:ℝ)
  score g := uniformScore J P (v g)
  bounded g := by
    rw [uniformScore,abs_mul]
    exact (mul_le_mul (prod_small _ _ (fun _ => abs_flag _))
      (prod_small _ _ (fun _ => bounded _ _)) (abs_nonneg _) zero_le_one).trans (by simp)
  shift := by
    intro a
    obtain ⟨e,he⟩ := h.translate a
    exact ⟨e,fun g => ⟨(he g).1,score_congr (fun _ _ => Iff.rfl) (he g).2,rfl⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem shifts_of_full {B C : Type} [DecidableEq B] [DecidableEq C]
    (φ : G → B → C → ZMod p) (full : ∀ z, z ∈ Translation.translations φ)
    (b : B) (c : C) (base : ∀ g, v g ∅ = φ g b c)
    (other : ∀ H ∈ J.powerset, H ≠ ∅ → ∃ i j, (i,j) ≠ (b,c) ∧ ∀ g, v g H = φ g i j) :
    Shifts J v := by
  constructor
  intro a
  obtain ⟨e,he⟩ := full (Pi.single b (Pi.single c a))
  refine ⟨e,fun g => ⟨by simp [base,he],?_⟩⟩
  intro H hH hn
  obtain ⟨i,j,ne,hij⟩ := other H hH hn
  by_cases h : i = b
  · subst i
    have h : j ≠ c := fun hj => ne (Prod.ext rfl hj)
    simp [hij,he,h]
  simp [hij,he,h]

end MRField.Phase
#print axioms MRField.Phase.shifts_of_full
