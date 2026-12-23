import MRField.PanelBudget
import MRField.DigitBound
import MRField.DigitChanges
import MRField.Release.QAInterpChoices

/-! # Fixed test lists chosen without a favorable vertex or access to alternatives -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
namespace MRField.ChangeLattice
open QAInterp Ambient Orbit Sampling MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Primes Ray Auxiliary Primes.Cells
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M b d n : ℕ}
    [hp : Fact p.Prime] {A : SAV.AbVar k}
    {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b₀ U ε : ℝ} {x i J : ℕ}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b₀ i J ε}
    {r : e.Axes l} (F : r.Panel e.event)
    (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool) (v : F.Vertex)
local notation "ϖ" => Coeff.pi p t
local notation "B₀" => tameMarks k
variable (N : Candidates A p t b)

def detectsOn (B : Marks k) (list : Fin d → SAV.GK k) : Prop :=
  Detects (T := ↥(carrier N)) ϖ (representation N)
    (tests N (QAInterp.support B F) (fixedAction F j ht ref side)) (awayTests B F) list

theorem lists_exist {R : ℕ} (hl : limited A p t (m+1) b R (F.χ v)) :
    ∃ (N : Candidates A p t b) (list : Fin (QAInterp.width A p l R) → SAV.GK k),
      detectsOn F j ht ref side N B₀ list := by
  obtain ⟨N,u,hc,bound⟩ := frozen_bound F j ht side v hl
  refine ⟨N,digit_list N (comparison_lc F j ht side v) B₀ (QAInterp.fixed F) (fixedAction F j ht ref side)
    (fun _ => comparison F j ht side v) u ?_ (fun _ _ _ _ => rfl) hc (panel_tame F) bound⟩
  intro w g hg
  exact signed_eq side (layer_order F j ht v) (layer_order F j ht ref) g
    (fixed_eq B₀ F v ref w g hg)

private def chooseTests (D : Candidates A p t b → (Fin d → SAV.GK k) → Prop) :=
  if h : ∃ N list, D N list then h.choose_spec.choose else fun _ => 1

def picked (b d : ℕ) : Fin d → SAV.GK k :=
  chooseTests (A := A) (p := p) (t := t) (b := b) (d := d)
    (fun N => detectsOn F j ht ref side N B₀)

theorem picked_eq (j' : Fin l) (v' : F.Vertex) (b d : ℕ) :
    picked F j ht ref side b d = picked F j' ht v' side b d := by
  unfold picked
  apply congrArg chooseTests
  funext N list
  unfold detectsOn tests
  rw [fixed_conditions F ht j j' ref v' B₀ side]

theorem picked_valid {R : ℕ} (hl : limited A p t (m+1) b R (F.χ v)) :
    ∃ N : Candidates A p t b,
      detectsOn F j ht ref side N B₀ (picked F j ht ref side b (QAInterp.width A p l R)) := by
  have h := lists_exist F j ht ref side v hl
  unfold picked chooseTests
  rw [dite_eq_left h]
  exact ⟨h.choose,h.choose_spec.choose_spec⟩

theorem picked_patch {R : ℕ} (hl : limited A p t (m+1) b R (F.χ v))
    (clean : ∀ w ∉ s.S, Ambient.Good A p w.resPrime) (E : ByOption F)
    (ok : NormalOptions F ht E) (Y : F.Matrix M) :
    ∃ N : Candidates A p t b,
      detectsOn F j ht ref side N (patch B₀ F E Y)
        (picked F j ht ref side b (QAInterp.width A p l R)) := by
  obtain ⟨N,detect⟩ := picked_valid F j ht ref side v hl
  let B := patch B₀ F E Y
  have same : QAInterp.support B F = QAInterp.support B₀ F := by
    funext w
    change dec B w.val = dec B₀ w.val
    have h : B.emb w.val = (B₀).emb w.val := by
      change (QAInterp.atSite B₀ F E Y w.val).emb w.val = _
      rw [atSite_fixed B₀ F E Y w.prop]
    unfold dec
    rw [h]
  have read := patch_reads B₀ F ht E Y (reads_on _ F (panel_tame F)) ok
  have incl := change_marks N (QAInterp.support B₀ F) (fixedAction F j ht ref side)
    (S := QAInterp.fixed F) B B₀ read (fun w hw => clean w fun h => hw (.inl h))
  refine ⟨N,?_⟩
  unfold detectsOn
  rw [same]
  exact fun x hx => detect x (incl hx)

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.picked_eq
#print axioms MRField.ChangeLattice.picked_patch
