import MRField.Release.QAInterpCommonSites

/-! Passage from the intrinsic residual group to the actual Kummer
test at every selected point, using one auxiliary Frobenius per axis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool) (v : F.Vertex)
  {P : QADuality.Piece A p t} (L : Working P)
namespace Working
variable (D : Marks k) (reserve : exceptions A p ⊆ s.S) (read : ReadsOn D F)
local notation "φ" => comparison F j ht side v
local notation "lc" => comparison_lc F j ht side v
local notation "ψ" => fixedTwist F j ht ref side
local notation "I" => awayTests D F
local notation "α" => L.action φ lc
local notation "σ" => frobs D F v

abbrev commonTests := L.tests (fixedRegion F) ψ

include reserve read in
theorem test_all {y : SAV.GK k → L.space} (hy : y ∈ L.commonTests F j ht ref side)
    (hz : (α).crossed (L.digits.value 1 ∘ y))
    (hi : ∀ g ∈ I, L.digits.value 1 (y g) = 0)
    (hs : ∀ i, L.digits.value 1 (y (σ i)) = 0) (i : QACorner.Point) :
    (L.digits.value 1 ∘ y) ∘ QACorner.Point.map k i ∈ (L.localRule φ lc i).test := by
  let w := QACorner.Point.place k i
  by_cases hw : w ∈ fixed F
  · exact L.at_fixed i φ lc (fixedRegion F) ψ hy ⟨i,hw⟩ (fun g => ⟨g,rfl⟩)
      (fun g => (fixed_everywhere F j ht ref side v ⟨i,hw⟩ _ ⟨g,rfl⟩).symm) 1
  have he : w ∉ exceptions A p := fun h => hw (.inl (reserve h))
  have safe : Safe A p w.resPrime := safe_out A fun h => he (contains_bad A p h)
  have hmark := hi (D.τ w) ⟨w,hw,rfl⟩
  by_cases moving : ∃ a, F.prime (v a) = w
  · obtain ⟨a,ha⟩ := moving
    apply L.by_zero D i hz
    have h : L.digits.value 1 (y (frob D w)) = 0 := by rw [← ha]; exact hs a
    exact L.first_dec hz safe (read w hw) hmark h
  have unram := unramified_group D (F.χ v) w (outside_ram F v w hw (not_exists.mp moving))
  apply L.by_boundary D i hz
  apply L.unramified_boundary D hz safe
  · exact good_frob A he (D.emb w) _ (pow_ne_zero _ hp.out.ne_zero)
  · exact fun g hg => signed_one side (layer_order F j ht v) _ (unram g hg)
  exact fun _ hg => L.first_inertia hz safe (read w hw) hmark hg

end Working
end QAInterp
#print axioms QAInterp.Working.test_all
