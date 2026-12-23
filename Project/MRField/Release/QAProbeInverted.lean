import MRField.Release.QAProbeNativeSwitch
import MRField.Release.QAProbeFlexible

/-! The host lists false first. Inverting the chosen inertia elements
gives the required positive switches for that side, while preserving
all vanishing at the ends. No change is made to the recorded digits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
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


def reversed (E : Marks k) : Marks k where
  emb := E.emb
  above := E.above
  τ w := (E.τ w)⁻¹
  inside w := by
    rw [map_inv]
    exact Subgroup.inv_mem _ (E.inside w)

def backwards (E : ByOption F) : ByOption F := fun i y => reversed (E i y)

theorem inverse_slope (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m)
    (u v : F.Vertex) (g : G₀) (i : Fin l) :
    slopeAt F j ht false u v g⁻¹ i = slopeAt F j ht true u v g i := by
  rw [slopeAt,slopeAt,map_inv,map_inv]
  exact congrArg _ (ratio_other F j ht false u v i ((Arch.group k).symm g)).symm

variable (D : Design F W) (E : ByOption F) (cols : Fin 3 → F.Vertex)

theorem inverse_mark (a : Rows W) (i : Fin l) :
    (D.withMarks (backwards E)).mark cols a i = ((D.withMarks E).mark cols a i)⁻¹ := by
  unfold Design.mark
  by_cases h : i ∈ W.s.pads
  · rw [dite_eq_left h,dite_eq_left h]
    exact map_inv (Arch.group k) _
  rw [dite_eq_right h,dite_eq_right h,inv_one]

theorem inverse_quiet (hs : badPlaces A p ⊆ s.S) (a : Rows W) (i : Fin l) :
    QAInterp.Quiet A p ((Arch.group k).symm ((D.withMarks (backwards E)).mark cols a i)) := by
  rw [Design.mark]
  split
  · rw [MulEquiv.symm_apply_apply]
    exact good_marks A p _ hs (F.outside _)
  rw [map_one]
  intro x n _
  rw [map_one]
  rfl

theorem false_slope (S : Shape A m t W) (ok : NormalOptions F S.ht E) (sep : Apart F W cols)
    (d : Boxes W) (a : Rows W) (i j : Fin l) :
    slopeAt F S.z S.ht false (cols 0) (alternative F W cols d)
      ((D.withMarks (backwards E)).mark cols a i) j =
      if j = i then (W.s.matchAt a d.1 i : Coeff.O p t) else 0 := by
  rw [inverse_mark,inverse_slope]
  exact Shape.mark_slope {S with sign := true} F E cols rfl ok sep d a i j

section
variable {G R ι : Type} [Group G] [CommRing R] [DecidableEq ι]
    {π : R} {z : ι} {J' : Finset ι} {V : Type} [AddCommGroup V]

theorem inv_zero (X : Side G π p z J' V) {g : G}
    (zero : ∀ I ⊆ J', X.read (X.cochain g) I = 0) :
    ∀ I ⊆ J', X.read (X.cochain g⁻¹) I = 0 := by
  have cross : MRChecks.Cochains.Crossed X.cochain := MRChecks.Expansion.crossed X.box
  have h0 := X.vanish zero
  have h1 := cross 1 g
  rw [one_mul,one_smul,h0,add_zero] at h1
  have hi := cross g⁻¹ g
  rw [inv_mul_cancel,← h1,h0,smul_zero,add_zero] at hi
  intro I hi'
  rw [← hi]
  simp [Side.read,QAProbe.Box.coord,hi']
end

theorem Box.inverse {S : Set (Site k)} {a : Table W k} {z : Fin l} (B : Box W S a t z)
    {g : G₀} (h : ∀ I ⊆ W.J, a g I = 0) (I : Finset (Fin l)) (hi : I ⊆ W.J) :
    a g⁻¹ I = 0 := by
  rw [← B.model _ _ hi]
  have hz (J : Finset (Fin l)) (hj : J ⊆ W.J) := (B.model g J hj).trans (h J hj)
  exact Prod.ext
    (inv_zero B.twin.X (g := g) (fun J hj => congrArg Prod.fst (hz J hj)) I hi)
    (inv_zero B.twin.Y (g := g) (fun J hj => congrArg Prod.snd (hz J hj)) I hi)

end QAProbe.Native
#print axioms QAProbe.Native.inverse_slope
#print axioms QAProbe.Native.inverse_mark
#print axioms QAProbe.Native.inverse_quiet
#print axioms QAProbe.Native.false_slope
#print axioms QAProbe.Native.inv_zero
#print axioms QAProbe.Native.Box.inverse
