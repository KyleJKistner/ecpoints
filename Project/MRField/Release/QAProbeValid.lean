import MRField.Release.QAProbeColumns
import MRField.Release.QAProbeInflation

/-! From the actual old coefficients and a descended primitive to
Batch.Valid. No continuity or ramification conditions on the assembled
sheets or on their simultaneous image are required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains
open Inflation
open scoped Classical

section
variable {K : IntermediateField ℚ ℂ} [NumberField K] {M V I : Type}
  [AddCommGroup M] [DistribMulAction (GK K) M] [Finite I]

theorem crossed_coordinates (S : FinPlace K → Prop) (x : GK K → M) (hx : Crossed x)
    (c : M → I → V) (sep : ∀ u v, (∀ i, c u i = c v i) → u = v)
    (hc : ∀ i, IsLocallyConstant (fun g => c (x g) i))
    (hz : ∀ t ∈ inertiaSet S, ∀ i, c (x t) i = c (x 1) i) : Inflated S x := by
  apply of_crossed _ hx
  · intro t ht
    have h := hx 1 1
    rw [one_mul,one_smul,left_eq_add] at h
    exact (sep _ _ (hz t ht)).trans h
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [eventually_all.mpr (fun i => (hc i).eventually_eq g)] with u hu
  exact sep _ _ hu

end

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
namespace Archive
variable (T : Archive W (GK (Arch.number k))) (L : T.Coordinates)
  (F) (j : Fin l) (ht : t ≤ m) (R : Reductions A t W) (v : Fin 3 → F.Vertex)

/-- Only the identification of actual residual coefficients. -/
def HasPairs : Prop := ∀ d g, ∀ H ⊆ W.J,
  ((T.sheet d).X ((T.sheet d).x g) H, (T.sheet d).Y ((T.sheet d).y g) H) =
    R.pair F j ht (v 0) (alternative F W v d) g H

include L in
theorem primary (hs : badPlaces A p ⊆ s.S) (eq : T.HasPairs F j ht R v) (d : Boxes W) :
    Inflated (QAProbe.allowed F v) (T.sheet d).x ∧
    Inflated (QAProbe.allowed F v) (T.sheet d).y := by
  let P (g : GK (Arch.number k)) (H : ↥W.J.powerset) :=
    ((T.sheet d).X ((T.sheet d).x g) H.val, (T.sheet d).Y ((T.sheet d).y g) H.val)
  have lc (H : ↥W.J.powerset) : IsLocallyConstant (fun g => P g H) := by
    simp only [P,eq _ _ _ (mem_powerset.mp H.prop)]
    exact R.pair_lc _ _ _ _ _ _
  have hz : ∀ g ∈ inertiaSet (QAProbe.allowed F v), ∀ H, P g H = P 1 H := by
    rintro g ⟨q,ρ,hout,hg⟩ H
    have e := mem_powerset.mp H.prop
    exact (eq _ _ _ e).trans ((R.sheet_quiet F j ht v hs d _ ρ hout hg).trans
      ((R.sheet_quiet F j ht v hs d _ ρ hout (Subgroup.one_mem _)).symm.trans
        (eq _ _ _ e).symm))
  exact ⟨crossed_coordinates _ _ ((T.old d.1 d.2).lawX d.1).crossed
      (fun x (H : ↥W.J.powerset) => (T.sheet d).X x H.val)
      (fun _ _ he => L.left _ _ _ fun H hh => he ⟨H,mem_powerset.mpr hh⟩)
      (fun H => (lc H).comp Prod.fst) (fun g hg H => congrArg Prod.fst (hz g hg H)),
    crossed_coordinates _ _ ((T.old d.1 d.2).lawY d.1).crossed
      (fun x (H : ↥W.J.powerset) => (T.sheet d).Y x H.val)
      (fun _ _ he => L.right _ _ _ fun H hh => he ⟨H,mem_powerset.mpr hh⟩)
      (fun H => (lc H).comp Prod.snd) (fun g hg H => congrArg Prod.snd (hz g hg H))⟩

end Archive

namespace Batch
variable (B : Batch F W 3) (idx : B.Index)

/-- Primitive descent is separate from the primary coefficients.
The support for the primitive can be strictly smaller. -/
theorem actual (hs : badPlaces A p ⊆ s.S) (j : Fin l) (ht : t ≤ m)
    (R : Reductions A t W) (D : Marks k)
    (eq : (B.data idx).HasPairs F j ht R idx.val.1)
    (mark : (B.data idx).τ = marksAt F W idx.val.1 D)
    (prim : ∀ d, Inflated (QAProbe.allowed F idx.val.1) ((B.data idx).sheet d).b) :
    B.Valid idx := by
  have xy := Archive.primary (T := B.data idx) (L := B.digits idx) (F := F)
    (j := j) (ht := ht) (R := R) (v := idx.val.1) hs eq
  constructor
  · intro d H
    have hx := (xy d).1.locally.comp (fun x => ((B.data idx).sheet d).X x H.val)
    have hy := (xy d).2.locally.comp (fun y => ((B.data idx).sheet d).Y y H.val)
    exact hx.prodMk (hy.prodMk ((prim d).locally.comp ((B.digits idx).scalar d H.val)))
  · intro a i
    rw [mark]
    exact marks_inertia _ _ _ _ _ _
  intro q ρ hout g hg d H
  unfold Archive.Coordinates.digits
  rw [(xy d).1.inertia ρ hout hg,(xy d).2.inertia ρ hout hg,(prim d).inertia ρ hout hg]

end Batch
end QAProbe
#print axioms QAProbe.crossed_coordinates
#print axioms QAProbe.Archive.primary
#print axioms QAProbe.Batch.actual
