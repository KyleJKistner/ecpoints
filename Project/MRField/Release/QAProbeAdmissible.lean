import MRField.Release.QAProbeShifts
import MRField.Release.QAProbeScaled

/-! Direct admission from the option palette, integral lattice data,
and the scalar primitive on the prescribed old support. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit MRChecks.Power
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) (v : Fin 3 → F.Vertex)
    (E : ByOption F) {n d q M : ℕ} (lists : Bool → Fin d → SAV.GK k)

open Inflation

def UniformColour (n : ℕ) : Prop := ∀ b : Boxes W, ∀ S ⊆ W.J,
    optionPair F E n lists (face F (v 0) (alternative F W v b) S) =
      optionPair F E n lists (v 0)

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

def SolvedScaled (b : Boxes W) : Prop :=
  ∃ S : P.Scaled F v b, ∃ f : G₀ → ZMod p,
    Inflated (P.sites F (v 0) (alternative F W v b)) f ∧
      ∀ g h, d1 f g h = S.T.oldCup g h

theorem solvable_scaled {b : Boxes W} (h : P.SolvedScaled F v b) :
    P.solvable F (v 0) (alternative F W v b) := by
  obtain ⟨S,f,lf,df⟩ := h
  exact P.from_solution F _ _ S.T S.models f lf.locally (fun _ ht => lf.right ht) df

theorem feasible_aligned (hs : badPlaces A p ⊆ s.S) (apart : Apart F W v)
    (pos : P.red.sign = true) (patch : P.Aligned F v E)
    (common : UniformColour (W := W) F v E lists n)
    (sh : P.Uses q (optionPair F E n lists (v 0)))
    (hq : q ≤ n) (depth : P.needed ≤ q) (prec : P.precision n)
    (data : ∀ b, P.SolvedScaled F v b) : P.Feasible F v := by
  have mono := patch.mono lists common
  exact ⟨fun b => ⟨(data b).choose.realization hs apart (patch.rotates pos)⟩,
    P.endpoints F v lists hs apart mono prec (patch.edges lists sh hq depth mono),
    fun b => P.solvable_scaled F v (data b)⟩

theorem solved_unchanged (D : Marks k) {b : Boxes W} (h : P.SolvedScaled F v b) :
    (P.usingMarks D).SolvedScaled F v b := by
  obtain ⟨S,f,hf,df⟩ := h
  exact ⟨⟨S.T,S.L,S.R,S.left,S.right⟩,f,hf,df⟩

/-- A single supplied §5 patch is enough for all sheets, with the
precision and shift depths used in the paper. The cleared maps and the
§6 primitive do not need this patch as an argument. -/
theorem admissible_of_patch {e : ℕ}
    (hs : badPlaces A p ⊆ s.S) (apart : Apart F W v) (pos : P.red.sign = true)
    (D : Marks k) (ok : NormalOptions F P.ht E)
    (Y : F.Matrix M) (sep : ∀ i, Function.Injective (F.prime ∘ Y i))
    (inY : ∀ b i, ∃ j, v b i = Y i j)
    (common : UniformColour (W := W) F v E lists (recordingDepth l e))
    (sh : P.Uses (shiftDepth e) (optionPair F E (recordingDepth l e) lists (v 0)))
    (depth : P.needed ≤ shiftDepth e) (data : ∀ b, P.SolvedScaled F v b) :
    P.admissible F v := by
  let Q := P.usingMarks (patch D F E Y)
  exact ⟨patch D F E Y, Q.feasible_aligned F v E lists hs apart pos
    (P.aligned_patch F v E D ok Y sep inY) common sh (shift_available l e) depth
    (Q.precision_of_bound depth) (fun b => P.solved_unchanged F v _ (data b))⟩

end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.solvable_scaled
#print axioms QAProbe.ReadingPlan.feasible_aligned
#print axioms QAProbe.ReadingPlan.solved_unchanged
#print axioms QAProbe.ReadingPlan.admissible_of_patch
