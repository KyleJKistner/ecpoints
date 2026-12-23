import MRField.Release.QAInterpSupport
import MRField.Release.QAInterpLoss
import MRField.Release.QAInterpRecovery

/-! Consequences for the very polynomial used by the punctured box.
All information outside the proper faces may be dropped. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw MRChecks.Interpolation
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d q : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (side : Bool)
  (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (c₀ : Trace A p t)
  (J' : Finset (Fin l))
  (raw : SAV.GK k → Finset (Fin l) → Trace A p t)
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => panelShift F j ht side Y u v c₀
local notation "Z" => fun S => F.corner Y (vertex u v S)

local notation "box" => insert j J'
variable
  (read : ∀ g, ∀ H ⊂ insert j J', eval (Coeff.pi p t) (raw g) H =
      panelShift F j ht side Y u v c₀ H g)
  (hit : ∀ S ⊂ insert j J', F.favorable (F.corner Y (vertex u v S)))
  (same : ∀ S ⊂ insert j J', F.color (F.corner Y (vertex u v S)) =
      F.color (F.corner Y (vertex u v ∅)))

include read in
theorem raw_difference (H : Finset (Fin l)) (hh : H ⊂ box) :
    diff X ∅ H = Coeff.pi p t ^ #H • (fun g => raw g H) :=
  recover_raw (Coeff.pi p t) X (insert j J') raw read H hh

include read hit same in
theorem raw_conditions (D : Marks k) (H : Finset (Fin l)) (hh : H ⊂ box) :
    (fun g => raw g H) ∈ conditions A (faceSupport F Y u v D ∅ H)
      (faceAction F j ht side Y u v ∅ H) := by
  refine face_conditions F j ht side Y u v c₀ D ∅ H ?_ ?_
    (recover_raw (Coeff.pi p t) X (insert j J') raw read H hh)
  · intro S hS
    rw [empty_union]
    exact hit S (Finset.ssubset_of_subset_of_ssubset hS hh)
  intro S hS
  rw [empty_union]
  exact same S (Finset.ssubset_of_subset_of_ssubset hS hh)

include read hit in
theorem raw_unramified (D : Marks k) (reserve : bad A p ⊆ s.S)
    (H : Finset (Fin l)) (hh : H ⊂ box)
    (w : Site k) (hw : w ∉ faceSites F Y u v ∅ H)
    (g : SAV.GK k) (hg : g ∈ Ambient.inertiaRegion (D.emb w) k) : raw g H = 0 := by
  refine face_unramified F j ht side Y u v c₀ D ∅ H ?_ reserve
    (recover_raw (Coeff.pi p t) X (insert j J') raw read H hh) w hw g hg
  intro S hS
  rw [empty_union]
  exact hit S (Finset.ssubset_of_subset_of_ssubset hS hh)

include read hit same in
theorem raw_continuous (top : ∀ g, raw g box = 0)
    (H : Finset (Fin l)) (hh : H ⊆ box) (n : ℕ) :
    IsLocallyConstant (fun g => (Submodule.Quotient.mk (raw g H) :
      Dig (Coeff.pi p t) n (Trace A p t))) := by
  by_cases h : H = box
  · subst H
    simp only [top]
    exact IsLocallyConstant.const _
  exact continuous_digits A _ _
    (raw_conditions F j ht side Y u v c₀ J' raw read hit same (tameMarks k) H
      (Finset.ssubset_iff_subset_ne.mpr ⟨hh,h⟩)) n

include read hit in
/-- The exact proper equation, useful before changing lattices.
There is no loss of digits coming from the cochain differential. -/
theorem raw_exact (out : j ∉ J') (g h : SAV.GK k) (H : Finset (Fin l)) (hh : H ⊂ box) :
    MRChecks.Action.factor (Coeff.pi p t) (slope G₀ u v (actSign p t side) g) H
        (j::J'.toList) • base G₀ u v (actSign p t side) (actionOn A p t) ∅ g
          (eval (Coeff.pi p t) (raw h) H) -
      eval (Coeff.pi p t) (raw (g*h)) H + eval (Coeff.pi p t) (raw g) H = 0 := by
  have nd : (j::J'.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using out,J'.nodup_toList⟩
  have sub : H ⊆ (j::J'.toList).toFinset := by simpa using (Finset.ssubset_iff_subset_ne.mp hh).1
  have eq := action G₀ u v (actSign p t side) ∅ H (by simp) _ nd sub g
  rw [empty_union] at eq
  have ok : atLayer A p t (m+1) ((G₀).χ (vertex u v H)) :=
    ((F.favorable_iff _).mp (hit H hh)).2
  have hc : Cross G₀ u v (actSign p t side) (actionOn A p t) H
      (values A G₀ u v side H) := by
    rw [values,point,dite_eq_left ok]
    exact kummer_cross A _
  have ce : Cross G₀ u v (actSign p t side) (actionOn A p t) H (X H) :=
    shifted_cross G₀ u v _ _ (values A G₀ u v side) c₀ H hc
  rw [read h H hh,read (g*h) H hh,read g H hh,ce g h]
  simp only [base,LinearMap.smul_apply,← mul_smul,eq]
  abel

end QAInterp
#print axioms QAInterp.raw_difference
#print axioms QAInterp.raw_conditions
#print axioms QAInterp.raw_unramified
#print axioms QAInterp.raw_continuous
#print axioms QAInterp.raw_exact
