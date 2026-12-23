import MRField.Release.QAProbeWorkingSource
import MRField.Release.QAProbeNativeSwitch

/-! Opposite switch laws and the two ends of a doubled grid. We
use the host selector on the supplied option marks. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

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
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule

open MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar QACorner
open Inflation
namespace Sheets.Pair
variable {S : Shape A m t W} {U₀ : Sheets S} {R : S.Form} {E : ByOption F}
    {M n q : ℕ} {Y : F.Matrix M} {u v : Fin l → Fin M}
    (B : U₀.Pair F E Y u v W.J n) (T : S.Actions R F Y u v)
    (cols : Fin 3 → F.Vertex) (d : Boxes W)
    (anchor : F.corner Y u = cols 0)
    (same : ∀ j ∈ W.J, F.corner Y v j = alternative F W cols d j)
    (pos : S.sign = true) (ok : NormalOptions F S.ht E) (sep : Apart F W cols)
    (hs : badPlaces A p ⊆ s.S)
local notation "D" => U₀.design F E
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "τ" => Design.mark (S.design F E) cols
local notation "φ" => Arch.group k

include anchor same pos ok sep

theorem signed (a : Rows W) (i j : Fin l) (hj : j ∈ W.J) :
    B.x.Z.digit (QACorner.residue p t) ((φ).symm (τ a i)) j =
      if j = i then (W.s.matchAt a d.1 i : ZMod p) else 0 := by
  have eq : face F (cols 0) v₀ {j} = face F (cols 0) (alternative F W cols d) {j} := by
    funext k
    by_cases he : k = j
    · subst k
      simp [face,same j hj]
    simp [face,he]
  have slope : slopeAt F S.z S.ht S.sign (cols 0) v₀ (τ a i) j =
      slopeAt F S.z S.ht S.sign (cols 0) (alternative F W cols d) (τ a i) j := by
    rw [slopeAt,slopeAt,ratio,ratio,eq]
  rw [Facets.digit,B.x.slope,MulEquiv.apply_symm_apply,anchor,slope,
    S.mark_slope F E cols pos ok sep d a i j]
  split <;> simp

include hs in
theorem left (a : Rows W) :
    (B.x.oldSide T.sx T.first S.kill).Switches (τ a) (W.s.matchAt a d.1) :=
  LevelSide.switches S.kill (B.primal T) _ (B.ontoX T) _ _
    (fun i => B.x.inert_base T.sx T.first (S.mark_quiet F E cols hs a i))
    (B.signed cols d anchor same pos ok sep a)

include hs in
theorem right (a : Rows W) :
    (B.y.oldSide T.sy T.second (Residue.dual_exponent R.f S.kill)).Switches (τ a)
      (-W.s.matchAt a d.1) := by
  refine LevelSide.switches (Residue.dual_exponent R.f S.kill) (B.dual T) _ (B.ontoY T) _ _
    (fun i => B.y.inert_base T.sy T.second (S.mark_quiet F E cols hs a i)) ?_
  intro i j hj
  rw [B.opposite,B.signed cols d anchor same pos ok sep a i j hj]
  split <;> simp

omit same pos ok sep in
theorem ends (B : U₀.Pair F E Y u v W.J n)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (depth : recordingDepth l q ≤ n)
    (bound : U₀.Bounds q) (listed : ∀ b i, ∃ w, cols b i = Y i w)
    (norm : ∀ i, endsAt W.s.l i ∨ endsAt W.s.r i → U₀.Normal F E n q (cols 0) i)
    (a : Rows W) (i : Fin l) (hi : endsAt W.s.l i ∨ endsAt W.s.r i)
    (I : Finset (Fin l)) (hI : I ⊆ W.J) : (D).val u₀ v₀ (τ a i) I = 0 := by
  have hp := ends_pad W hi
  obtain ⟨b,hb⟩ : ∃ w, pickAt F cols (a ⟨i,hp⟩) i = Y i w := by
    unfold pickAt
    split <;> exact listed _ i
  rw [S.mark_eq F E cols a i hp,hb]
  exact B.normalized apart depth bound i (by rw [anchor]; exact norm i hi) b I hI

end Sheets.Pair
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.Pair.signed
#print axioms QAProbe.Native.Sheets.Pair.left
#print axioms QAProbe.Native.Sheets.Pair.right
#print axioms QAProbe.Native.Sheets.Pair.ends
