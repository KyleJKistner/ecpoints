import MRField.FiniteCuts
import MRField.FiniteLayout
import MRField.FaceHull

/-! # Indexing the possible readings independently of the measured limit -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored MRChecks.Layout MRChecks.Directions
open scoped Classical
variable {l r colors p : ℕ} [Fact p.Prime]
  {R L M N G : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] [Mul G] {π : R}
  (ρ : G → Module.End R M) (σ : G → Module.End R N)
  (D : Data π r l colors L M N)

/-- Only the support table and the front are needed to choose the common test. -/
structure Candidate (e : ℕ) where
  T : Table l L
  c : Fin colors
  B : Set (Fin l)
  cover : D.Covered ρ σ T c B
  live : ∃ y : N, y ∉ multiples π (e+1) N

namespace Candidate
variable {ρ σ D} {e : ℕ} (a : Candidate ρ σ D e)

theorem finite [Finite L] : Finite (Candidate ρ σ D e) := by
  apply Finite.of_injective (fun a : Candidate ρ σ D e => (a.T,a.c,a.B))
  rintro ⟨T,c,B,_,_⟩ ⟨T',c',B',_,_⟩ eq
  dsimp only at eq
  obtain ⟨e₁,h⟩ := Prod.mk.inj eq
  obtain ⟨e₂,e₃⟩ := Prod.mk.inj h
  subst T' c' B'
  rfl

theorem first_stable (g : G) : ∀ x ∈ D.P a.T a.c a.B, ρ g x ∈ D.P a.T a.c a.B :=
  (Data.stable ρ σ a.cover g).1

theorem second_stable (g : G) : ∀ y ∈ D.Q a.T a.c a.B, σ g y ∈ D.Q a.T a.c a.B :=
  (Data.stable ρ σ a.cover g).2

abbrev Test (p : ℕ) [Fact p.Prime] := D.Test a.T a.c a.B p

structure View where
  K : Finset (Fin l)
  z : Fin l
  o : Fin l
  hz : z ∈ K
  ho : o ∉ K
  front : ↑(insert o K) ⊆ a.B
  split : Split (K.erase z)

namespace View

theorem finite : Finite a.View := by
  have := choices_finite l
  let f : a.View → DirectionsAt l := fun v => ⟨v.K,v.z,v.o,v.split⟩
  apply Finite.of_injective f
  rintro ⟨K,z,o,_,_,_,s⟩ ⟨K',z',o',_,_,_,s'⟩ e
  change (⟨K,⟨z,(o,s)⟩⟩ : DirectionsAt l) = ⟨K',⟨z',(o',s')⟩⟩ at e
  cases e
  rfl

variable {a} (v : a.View) (P : a.Test p)
abbrev plan := P.plan v.split

theorem z_out : v.z ∉ (v.K.erase v.z) := Finset.notMem_erase _ _
theorem o_out : v.o ∉ (v.K.erase v.z) := fun h => v.ho (Finset.mem_of_mem_erase h)
theorem different : v.z ≠ v.o := fun eq => v.ho (eq ▸ v.hz)

end View
end Candidate
end MRField.FinitePair
#print axioms MRField.FinitePair.Candidate.finite
#print axioms MRField.FinitePair.Candidate.first_stable
#print axioms MRField.FinitePair.Candidate.View.finite
