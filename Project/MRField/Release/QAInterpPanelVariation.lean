import MRField.Release.QAInterpVariation
import MRField.Release.QAInterpAtMarks
import MRField.Release.QAInterpCommonSites

/-! A single varying direction at a marked option. Only color
equalities on proper faces are used, including at the upper option. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
namespace QAInterp.Cut
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d q h₀ b₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event}
  {j : Fin l} {ht : t ≤ m}
  {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {side : Bool}
variable (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "η" => atVertex G₀ u v side
local notation "W" => fun S => F.corner Y (vertex u v S)
local notation "sites" => faceSites F Y u v ∅ D
variable (many : 2 < #(insert j J')) (marks : Marks k)
local notation "sw" => switch G₀ u v (actSign p t side)
local notation "τ" => QACorner.Point.map k
local notation "place" => QACorner.Point.place k

theorem stationary_fixed (x : QACorner.Point) (hx : place x ∈ QAInterp.fixed F) :
    QACorner.ConstantAt j J' η x := by
  intro S _ g
  exact fixed_everywhere F j ht (W D) side (W S) ⟨x,hx⟩ _ ⟨g,rfl⟩

include same many

theorem option_neutral (i : Fin l) (a : Fin M)
    (B : Finset (Fin l)) (sub : B ⊆ D) (small : #B ≤ 1)
    (w : Fin l) (hw : w ∈ D) (out : w ∉ B)
    (h₀ : vertex u v B i = a) (h₁ : vertex u v (insert w B) i = a)
    (g : QACorner.Point.group k (marks.point (F.prime (Y i a)))) :
    sw w (marks.restrict (F.prime (Y i a)) g) = 1 := by
  have hs : insert w B ⊂ D := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset_iff.mpr ⟨hw,sub⟩,?_⟩
    intro eq
    have e := congrArg card eq
    rw [card_insert_of_notMem out] at e
    omega
  have hb := Finset.ssubset_of_subset_of_ssubset (subset_insert _ _) hs
  exact switch_neutral _ _ _ _ _ _ out _
    (option_action same (marks.restrict _) marks i a (marks.in_dec _) (insert w B) B hs hb h₁ h₀ g)

theorem unchanged_at (i : Fin l) (eq : ∀ S ⊆ D, vertex u v S i = u i) :
    QACorner.ConstantAt j J' η (marks.point (F.prime (Y i (u i)))) := by
  apply constant_of_switch
  intro w hw g
  exact option_neutral same many marks i _ ∅ (empty_subset _) (by simp) w hw (notMem_empty _)
    (eq ∅ (empty_subset _)) (eq _ (singleton_subset_iff.mpr hw)) g

theorem lower_at (i : Fin l) :
    QACorner.VariesAt j J' η (marks.point (F.prime (Y i (u i)))) i := by
  apply varies_of_switch
  intro w hw ne g
  exact option_neutral same many marks i _ ∅ (empty_subset _) (by simp) w hw (notMem_empty _)
    (by simp [vertex]) (by simp [vertex,ne.symm]) g

theorem upper_at (i : Fin l) (hi : i ∈ D) :
    QACorner.VariesAt j J' η (marks.point (F.prime (Y i (v i)))) i := by
  apply varies_of_switch
  intro w hw ne g
  exact option_neutral same many marks i _ {i} (singleton_subset_iff.mpr hi) (by simp)
    w hw (by simpa using ne) (by simp [vertex]) (by simp [vertex]) g

end QAInterp.Cut
#print axioms QAInterp.Cut.stationary_fixed
#print axioms QAInterp.Cut.option_neutral
#print axioms QAInterp.Cut.unchanged_at
#print axioms QAInterp.Cut.lower_at
#print axioms QAInterp.Cut.upper_at
