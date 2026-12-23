import MRField.Release.QACornerRows
import MRField.Release.QACornerTwoOptions
import MRField.Release.QACornerArrangement

/-! # All local cases of a punctured matrix

Only the proper-face outgoing colors are required. The selected
generators at the distinguished sites remain explicit, to allow
the finite inertia readings there to be compared with the shifts.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
namespace QACorner.Rows
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (Y : F.Matrix M) (u v : Fin l → Fin M)
  (z : Fin l) (I : Finset (Fin l)) (ht : t ≤ m)
local notation "D" => insert z I
local notation "B" => matrixGrid F z ht Y
local notation "η" => atVertex B u v false
local notation "G" => SAV.GK k
local notation "K₀" => Arch.number k

local notation "R" => row F Y u v
local notation "S" => retain F Y u v z I
variable {F Y u v z I} {n : ℕ} (ready : Ready A s n)
    (d : Distinct F Y u v z I) (colors : Colors F Y u v z I)

include ready d colors in
theorem retained (w : ↥S) : ConstantAt z I η (standard w.val) ∨
    ∃ a ∈ I, Moving A z I η n (standard w.val) a := by
  have atPlace := Point.standard_place w.val
  rcases w.prop with hw | ⟨a,ne,ha⟩
  · exact .inl (reserved F Y u v z I ht _ (atPlace.symm ▸ hw))
  by_cases h : a ∈ I
  · right
    refine ⟨a,h,?_⟩
    have mem : a ∈ D := mem_insert_of_mem h
    have diff := d.options a mem
    rcases ha with low | high
    · have here := atPlace.trans low.symm
      obtain ⟨g,act⟩ := at_option (z := z) ht ready a ∅ D _ here diff
      exact ⟨varies ht colors (empty_subset _) a mem _ here,g,.inl act⟩
    have here := atPlace.trans high.symm
    obtain ⟨g,act⟩ := at_option (z := z) ht ready a D ∅ _ here diff.symm
    exact ⟨varies ht colors (Subset.refl _) a mem _ here,g,.inr act⟩
  have out : a ∉ D := by simp [ne,h]
  have eq : R D a = R ∅ a := by simp [row,Experiment.Axes.Panel.corner,vertex,out]
  rw [eq,or_self] at ha
  exact .inl (unchanged ht colors a out _ (atPlace.trans ha.symm))

variable (o e' : Point) (old : Point.place k o = F.prime (row F Y u v ∅ z))
    (new : Point.place k e' = F.prime (row F Y u v (insert z I) z))

include ready d colors old new in
theorem arrange {g₀ : Point.group k o} {g₁ : Point.group k e'}
    (act₀ : Kummer.Active (r := o.1) A o.2 n (η ∅) (η D) g₀)
    (act₁ : Kummer.Active (r := e'.1) A e'.2 n (η D) (η ∅) g₁) :
    Arrangement A z I η n S o e' g₀ g₁ := by
  refine ⟨?_,?_,?_,varies ht colors (empty_subset _) z (mem_insert_self _ _) _ old,
    varies ht colors (Subset.refl _) z (mem_insert_self _ _) _ new,act₀,act₁,
    retained ht ready d colors,?_⟩
  · by_contra h
    have h' := colors.size
    rw [not_nonempty_iff_eq_empty.mp h,insert_empty_eq,card_singleton] at h'
    omega
  · rw [old]
    exact avoid F Y u v z I _
  · rw [new]
    exact avoid F Y u v z I _
  intro w hw h₀ h₁
  have ok := ready.good w (fun h => hw (.inl (.inl h)))
  rw [old] at h₀
  rw [new] at h₁
  exact ⟨ok.1,ok.2,outside F Y u v z I ht w hw h₀ h₁⟩

include ready d colors old new in
theorem arrangement : ∃ g₀ g₁, Arrangement A z I η n S o e' g₀ g₁ := by
  obtain ⟨g₀,g₁,h₀,h₁⟩ := both_options ht ready d o e' old new
  exact ⟨g₀,g₁,arrange ht ready d colors o e' old new h₀ h₁⟩

end QACorner.Rows
#print axioms QACorner.Rows.retained
#print axioms QACorner.Rows.arrange
#print axioms QACorner.Rows.arrangement
