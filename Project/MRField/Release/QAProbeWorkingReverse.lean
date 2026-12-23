import MRField.Release.QAProbeWorkingAgree

/-! The Surface flags are recorded from the displayed option back
toward the anchor. Reversing all the directions gives the sign
(-1)^|H| and preserves the scaled lattice condition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 6200
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

namespace Reverse
open MRChecks.Raw
variable {ι V : Type} [DecidableEq ι] [AddCommGroup V]

theorem parity {H A : Finset ι} (h : A ⊆ H) :
    (-1:ℤ)^#H * (-1:ℤ)^(#H - #(H \ A)) = (-1:ℤ)^(#H - #A) := by
  have ha := card_le_card h
  rw [card_sdiff_of_subset h,Nat.sub_sub_self ha,← pow_add,
    show #H + #A = (#H - #A) + 2 * #A by omega,pow_add,pow_mul]
  norm_num

theorem diff_eq (X Y : Finset ι → V) (H : Finset ι)
    (h : ∀ A ⊆ H, X A = Y (H \ A)) :
    diff X ∅ H = (-1:ℤ)^#H • diff Y ∅ H := by
  unfold diff
  rw [Finset.smul_sum]
  refine sum_bij' (fun A _ => H \ A) (fun A _ => H \ A) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  intro A ha
  have sub := mem_powerset.mp ha
  rw [empty_union,empty_union,h A sub,smul_smul,parity sub]

end Reverse

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)

open MRChecks.Power MRChecks.Raw
variable {V U R : Type} [AddCommGroup V] [AddCommGroup U]
    [Module (Coeff.O p t) V] [Module (Coeff.O p t) U] [AddCommGroup R]

theorem Column.reverse (D : Column F V U R) (u v : F.Vertex) (H : Finset (Fin l)) :
    D.raw u v H = (-1:ℤ)^#H • D.raw (face F u v H) u H := by
  apply Reverse.diff_eq
  intro A h
  apply congrArg D.val
  funext i
  by_cases hi : i ∈ A
  · simp [face,hi,h hi]
  by_cases hk : i ∈ H <;> simp [face,hi,hk]

theorem Column.Fits.reverse {D : Column F V U R} {u v : F.Vertex} {H : Finset (Fin l)}
    (fit : D.Fits (face F u v H) u H) : D.Fits u v H := by
  intro g
  obtain ⟨y,hy⟩ := fit g
  refine ⟨(-1:ℤ)^#H • y,?_⟩
  rw [D.reverse u v H,Pi.smul_apply,hy,map_zsmul,smul_comm]

theorem Sheets.Fits.reverse {S : Shape A m t W} {T : Sheets S} {u v : F.Vertex} {H : Finset (Fin l)}
    (fit : T.Fits F (face F u v H) u H) : T.Fits F u v H :=
  ⟨fit.1.reverse,fit.2.reverse⟩

end QAProbe.Native
#print axioms QAProbe.Native.Reverse.parity
#print axioms QAProbe.Native.Reverse.diff_eq
#print axioms QAProbe.Native.Column.reverse
#print axioms QAProbe.Native.Column.Fits.reverse
#print axioms QAProbe.Native.Sheets.Fits.reverse
