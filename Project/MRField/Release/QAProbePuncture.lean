import MRField.Release.QAProbeCleared
import MRField.Release.QAProbeVertex
import MRField.Release.QAInterpScaled

/-! Recover a genuine punctured expansion from proper coefficients
alone. A change at the distinguished direction is allowed. No assumption
on its top difference or on the missing vertex occurs. -/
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


open MRChecks.Raw MRChecks.Interpolation MRChecks.Power
variable {j : Fin l} {ht : t ≤ m} {sign : Bool} {shift : Trace A p t}
  {u v w : F.Vertex} {B H : Finset (Fin l)} {o : Fin l}

namespace LatticeMap
variable {V : Type} [AddCommGroup V] (L : LatticeMap A p t V)

def Proper (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m)
    (sign : Bool) (shift : Trace A p t) (u v : F.Vertex) (B : Finset (Fin l)) : Prop :=
  ∀ H ⊂ insert j B, L.Cleared F j ht sign shift u v H

variable {L}

theorem Cleared.proper (ok : L.Cleared F j ht sign shift u v B) (same : v j = u j) :
    L.Proper F j ht sign shift u v B :=
  fun _ h => (ok.constant same).restrict (Finset.ssubset_iff_subset_ne.mp h).1

namespace Proper
variable (ok : L.Proper F j ht sign shift u v B)

include ok in
theorem lift (out : j ∉ B) :
    ∃ z : (L.action F j ht sign u v).Coefficients j B,
      ∀ g, ∀ I ⊂ insert j B,
        L.f (oldCoeff F j ht sign shift u v g I) = Coeff.pi p t ^ L.d • z.raw g I := by
  let D := insert j B
  let π := Coeff.pi p t
  let Y := oldCoeff F j ht sign shift u v
  let raw := fun (g : G₀) (I : Finset (Fin l)) => if I = D then 0 else Y g I
  let inc := LinearMap.id (R := Coeff.O p t) (M := L.T)
  have mem (g : G₀) (I) (hi : I ⊂ D) :
      ∃ y : L.T, L.f (raw g I) = π ^ L.d • inc y := by
    rw [show raw g I = Y g I from ite_eq_right (Finset.ssubset_iff_subset_ne.mp hi).2]
    exact (ok I hi).mem g I (Finset.Subset.refl _)
  obtain ⟨f,top,hf,-⟩ := QAInterp.Scaled.choose L.f inc D raw L.d π
    (fun g => ite_eq_left rfl) mem
  have eq (g : G₀) (I) (hi : I ⊂ D) : L.f (Y g I) = π^L.d • f g I := by
    have e := hf g I (Finset.ssubset_iff_subset_ne.mp hi).1
    rw [show raw g I = Y g I from ite_eq_right (Finset.ssubset_iff_subset_ne.mp hi).2] at e
    exact e
  refine ⟨⟨f,top,?_⟩,eq⟩
  intro g h I hi
  let d := j :: B.toList
  let E := L.action F j ht sign u v
  have ev (x : G₀) : L.f (eval π (Y x) I) = π^L.d • eval π (f x) I :=
    QAInterp.Scaled.evaluation L.f inc I Y f
      (fun y H hh => eq y H (Finset.ssubset_of_subset_of_ssubset hh hi))
      x I (Finset.Subset.refl _)
  have nd : d.Nodup := List.nodup_cons.mpr ⟨by simpa using out,B.nodup_toList⟩
  have sub : I ⊆ d.toFinset := by simpa [d] using (Finset.ssubset_iff_subset_ne.mp hi).1
  apply L.reg L.d
  change π^L.d • eval π (f (g*h)) I =
    π^L.d • (E.twist d I g (eval π (f h) I) + eval π (f g) I)
  rw [smul_add,← map_smul,← ev,← ev,← ev]
  have cross := (ok I hi).trace.cross g h d nd sub (Finset.Subset.refl I)
  have e := congrArg L.f cross
  rw [map_add,map_smul,← L.base_apply F j ht sign u v] at e
  exact e

def coefficients (out : j ∉ B) (h : L.Proper F j ht sign shift u v B) :
    (L.action F j ht sign u v).Coefficients j B :=
  (h.lift out).choose

include ok in
theorem projected (out : j ∉ B) (g : G₀) (I : Finset (Fin l)) (hi : I ⊆ B) :
    L.f (oldCoeff F j ht sign shift u v g I) =
      Coeff.pi p t ^ L.d • (coefficients out ok).raw g I :=
  (ok.lift out).choose_spec g I (Finset.ssubset_of_subset_of_ssubset hi
    (Finset.ssubset_insert out))

end Proper
end LatticeMap
end QAProbe

#print axioms QAProbe.LatticeMap.Cleared.proper
#print axioms QAProbe.LatticeMap.Proper.lift
#print axioms QAProbe.LatticeMap.Proper.projected
