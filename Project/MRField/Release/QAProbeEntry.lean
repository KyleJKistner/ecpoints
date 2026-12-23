import MRField.Release.QAProbeEnlarged

/-! The old entry from the actual option marks, the two enlarged
integral faces and the §6 scalar calculation. No marks, boxes, actions
or descended cochains are required of the scalar calculation. -/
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
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

open Inflation
namespace ReadingPlan
variable {P : ReadingPlan A m t W} {v : Fin 3 → F.Vertex} {b : Boxes W}

namespace Lattices
variable (D : P.Lattices)

def marked (E : Marks k) : (P.usingMarks E).Lattices where
  left := D.left
  right := D.right
  first := D.first
  second := D.second

variable {D} {w : F.Vertex}

theorem Enlarged.marked (H : D.Enlarged F v b w) (E : Marks k) :
    (D.marked E).Enlarged F v b w := ⟨H.other,H.same,H.left,H.right⟩

end Lattices

variable [act : DistribMulAction (GK (Arch.number k)) (ZMod p)]

def ScalarAt (P : ReadingPlan A m t W) (F : r.Panel e.event) (u w : F.Vertex) : Prop :=
  ∃ f : G₀ → ZMod p, IsLocallyConstant f ∧
    (∀ g ∈ inertiaSet (P.sites F u w), f g = 0) ∧
    ∀ g h, d1 f g h = P.cupAt F u w g h

namespace Lattices
variable {D : P.Lattices} {w : F.Vertex} {n d q M : ℕ}
    {lists : Bool → Fin d → SAV.GK k}

/-- The §6 input may be made after descending both old cochains and
their cup to the smaller group. It need only return a cochain upstairs. -/
theorem Enlarged.solve (H : D.Enlarged F v b w)
    (hs : badPlaces A p ⊆ s.S) (mono : P.Mono F v lists n)
    (prec : P.precision n) (norm : P.Norm F (v 0) P.z)
    (read : ReadsP p P.marks (F.prime (v 0 P.z)))
    (primitive :
      Inflated (P.sites F (v 0) (alternative F W v b)) H.old.scaled.T.X.cochain →
      Inflated (P.sites F (v 0) (alternative F W v b)) H.old.scaled.T.Y.cochain →
      Two (P.sites F (v 0) (alternative F W v b)) (P.cupAt F (v 0) (alternative F W v b)) →
      P.ScalarAt F (v 0) (alternative F W v b)) :
    P.SolvedScaled F v b := by
  have ext := H.extra H.old.punctured
  obtain ⟨dx,dy⟩ := H.old.scaled.primary hs mono prec norm read ext
  obtain ⟨f,lf,hf,eq⟩ := primitive dx dy (ext.descend hs mono prec norm read)
  refine H.old.scaled.scalar hs mono prec norm read ext f lf hf ?_
  rw [← P.cup_eq _ _ _ _ H.old.scaled.models]
  exact eq

variable (D) (F v) (E : ByOption F) (lists : Bool → Fin d → SAV.GK k)

theorem admissible (hs : badPlaces A p ⊆ s.S) (apart : Apart F W v)
    (pos : P.red.sign = true) (ok : NormalOptions F P.ht E)
    (Y : F.Matrix M) (sep : ∀ i, Function.Injective (F.prime ∘ Y i))
    (inY : ∀ b i, ∃ j, v b i = Y i j)
    (common : UniformColour (W := W) F v E lists (recordingDepth l q))
    (sh : P.Uses (shiftDepth q) (optionPair F E (recordingDepth l q) lists (v 0)))
    (depth : P.needed ≤ shiftDepth q)
    (enlarge : ∀ b, ∃ w, D.Enlarged F v b w)
    (primitive : ∀ b, Two (P.sites F (v 0) (alternative F W v b))
        (P.cupAt F (v 0) (alternative F W v b)) →
      P.ScalarAt F (v 0) (alternative F W v b)) :
    P.admissible F v := by
  let marks := patch (tameMarks k) F E Y
  let Q := P.usingMarks marks
  have align : Q.Aligned F v E := P.aligned_patch F v E (tameMarks k) ok Y sep inY
  have read : ReadsOn marks F := patch_reads (tameMarks k) F P.ht E Y
    (reads_on _ F (panel_tame F)) ok
  have prec := Q.precision_of_bound (e := q) depth
  refine ⟨marks,Q.feasible_aligned F v E lists hs apart pos align common sh
    (shift_available l q) depth prec ?_⟩
  intro b
  obtain ⟨w,H⟩ := enlarge b
  exact (H.marked marks).solve hs (align.mono lists common) prec
    (align.anchor lists sh (shift_available l q) depth) (read _ (prime_out F _))
    (fun _ _ => primitive b)

theorem valid (hs : badPlaces A p ⊆ s.S) (ha : P.admissible F v) :
    ∃ idx : (P.portfolio F).Index,
      (P.portfolio F).Valid idx ∧ idx.val.1 = v ∧
      ((P.portfolio F).data idx).observed = P.red.span F P.z P.ht v ∧
      ∀ b, ((P.portfolio F).data idx).topAt b =
        P.reading F (v 0) (alternative F W v b) :=
  ⟨P.entry F v ha,P.valid_entry F hs _,rfl,rfl,fun _ => rfl⟩

end Lattices
end ReadingPlan
end QAProbe

#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.marked
#print axioms QAProbe.ReadingPlan.Lattices.Enlarged.solve
#print axioms QAProbe.ReadingPlan.Lattices.admissible
#print axioms QAProbe.ReadingPlan.Lattices.valid
