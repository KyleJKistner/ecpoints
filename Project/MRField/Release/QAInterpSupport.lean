import MRField.Release.QAInterpReadings
import MRField.Release.QAInterpBoundary

/-! Local conditions for a face inside a punctured matrix.
The fixed places include every unvaried option of the face. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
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
  (D : Marks k) (B H : Finset (Fin l))
  (hit : ∀ S ⊆ H, F.favorable (F.corner Y (vertex u v (B ∪ S))))
  (common : ∀ S ⊆ H, F.color (F.corner Y (vertex u v (B ∪ S))) =
    F.color (F.corner Y (vertex u v B)))
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => panelShift F j ht side Y u v c₀
local notation "Z" => fun S => F.corner Y (vertex u v S)

def faceFixed : Set (Site k) :=
  {w | w ∈ fixed F ∨ ∃ i ∉ H, F.prime ((Z B) i) = w}

def faceSites : Set (Site k) :=
  {w | w ∈ fixed F ∨ ∃ S ⊆ H, ∃ i, F.prime ((Z (B ∪ S)) i) = w}

def faceSupport (w : ↥(faceFixed F Y u v B H)) := dec D w.val

def faceAction (_ : ↥(faceFixed F Y u v B H)) (g : SAV.GK k) := atVertex G₀ u v side B g

include common in
theorem agree_on_face (S : Finset (Fin l)) (hS : S ⊆ H)
    (w : ↥(faceFixed F Y u v B H)) (g : SAV.GK k) (hg : g ∈ dec D w.val) :
    F.χ (Z (B ∪ S)) g = F.χ (Z B) g := by
  obtain ⟨w,hw⟩ := w
  rcases hw with hw | ⟨i,hi,rfl⟩
  · exact fixed_eq D F _ _ ⟨w,hw⟩ g hg
  have eq : (Z B) i = (Z (B ∪ S)) i := by
    simp only [Experiment.Axes.Panel.corner,vertex,mem_union,notMem_mono hS hi,or_false]
  exact (agree D _ _ _ (F.local_color eq (common S hS).symm) g hg).symm

include hit common in
theorem face_conditions {y : SAV.GK k → Trace A p t}
    (hy : diff X B H = Coeff.pi p t ^ #H • y) :
    y ∈ conditions A (faceSupport F Y u v D B H) (faceAction F j ht side Y u v B H) := by
  refine divided_conditions A _ _ G₀ u v side c₀ B H ?_ ?_ hy
  · intro S hS
    exact ((F.favorable_iff _).mp (hit S hS)).2
  intro S hS w g hg
  exact signed_eq side ((G₀).order _) ((G₀).order _) g
    (agree_on_face F Y u v D B H common S hS w g hg)

theorem outside_zero (reserve : bad A p ⊆ s.S)
    (S : Finset (Fin l)) (hs : F.favorable (Z S))
    (w : Site k) (hw : w ∉ fixed F) (off : ∀ i, F.prime ((Z S) i) ≠ w)
    (g : SAV.GK k) (hg : g ∈ Ambient.inertiaRegion (D.emb w) k) :
    X S g = 0 := by
  have safe : Quiet A p g := by
    obtain ⟨g,hg,rfl⟩ := hg
    exact safe_out A (w := w) (fun h => hw (.inl (reserve h))) (D.emb w)
      ((Arch.group k).symm g) (by rwa [MulEquiv.apply_symm_apply])
  have triv : atVertex G₀ u v side S g = 1 := signed_one side ((G₀).order _) _
    (unramified_group D _ w (outside_ram F _ w hw off) g hg)
  refine shifted_zero A G₀ u v side _ _ S g safe triv ?_
  have ok := ((F.favorable_iff _).mp hs).2
  change point A p t m side (F.χ (Z S)) g = 0
  rw [point,dite_eq_left ok]
  exact inertia A _ g safe triv

include hit in
theorem face_unramified (reserve : bad A p ⊆ s.S)
    {y : SAV.GK k → Trace A p t} (hy : diff X B H = Coeff.pi p t ^ #H • y)
    (w : Site k) (hw : w ∉ faceSites F Y u v B H)
    (g : SAV.GK k) (hg : g ∈ Ambient.inertiaRegion (D.emb w) k) : y g = 0 := by
  apply regular_tate p t (Geom A) (#H)
  dsimp only
  rw [smul_zero]
  have eq : Coeff.pi p t ^ #H • y g = diff X B H g := congrFun hy.symm g
  rw [eq,diff,Finset.sum_apply]
  refine sum_eq_zero fun S hS => ?_
  have sub := mem_powerset.mp hS
  have he := outside_zero F j ht side Y u v c₀ D reserve _ (hit S sub) w
    (fun h => hw (.inl h)) (fun i h => hw (.inr ⟨S,sub,i,h⟩)) g hg
  rw [Pi.smul_apply,he,smul_zero]

end QAInterp
#print axioms QAInterp.agree_on_face
#print axioms QAInterp.face_conditions
#print axioms QAInterp.outside_zero
#print axioms QAInterp.face_unramified
