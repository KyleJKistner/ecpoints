import MRField.Release.QAInterpPanel
import MRField.Release.QACornerLayout

/-! # Full decomposition comparisons at arbitrary prolongations -/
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
open Experiment.Axes.Panel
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

omit hp in
theorem match_at (i : Point) {χ χ' : Character k}
    (he : (Arch.idele k χ).component (Point.place k i).place =
      (Arch.idele k χ').component (Point.place k i).place)
    (g : Point.group k i) : χ (Point.map k i g) = χ' (Point.map k i g) := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  have h1 : (Arch.idele k (χ / χ')).component (Point.place k i).place = 1 := by
    rw [map_div,Hecke.component_div,he,div_self']
  have hm : Match (Arch.marks k (χ / χ')) (Arch.idele k (χ / χ')) := GalChar.match_hecke _
  obtain ⟨x,hx⟩ := (hm.localInfo i.2).decomposition.le ⟨g,rfl⟩
  change (Arch.idele k (χ / χ')).component (Point.place k i).place x =
    (Arch.marks k (χ / χ')) (resK _ _ g) at hx
  rw [h1] at hx
  change (1 : qbar) = (χ / χ') (Point.map k i g) at hx
  rw [Char.div_apply] at hx
  exact (div_eq_one_iff_eq (χ'.ne_zero _)).mp hx.symm

omit hp in
theorem unramified_at (i : Point) (χ : Character k)
    (out : Point.place k i ∉ Cond.ram (Arch.idele k χ))
    (g : Point.group k i) (hg : g.val ∈ inertia i.1.val) : χ (Point.map k i g) = 1 := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  rw [Cond.mem_ram,not_not] at out
  exact (Match.unramified_iff i.2 (GalChar.match_hecke (Arch.marks k χ))).mp out g hg

abbrev row (S : Finset (Fin l)) := F.corner Y (vertex u v S)
local notation "R" => row F Y u v

theorem reserved (j : Point) (w : Point.place k j ∈ fixed F) :
    ConstantAt z I η j := by
  intro S _ g
  apply signed_eq
  apply match_at
  have hn : 1 < p^(m+1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)
  rcases w with hw | ⟨idx,hw⟩
  · exact F.on_reserve hn (R S) (R D) _ (Ray.in_region.mpr hw)
  rw [← hw]
  exact F.frozen hn (R S) (R D) idx

theorem omitted (j : Point) (w : Point.place k j ∉ fixed F)
    (S : Finset (Fin l)) (away : ∀ a, F.prime (R S a) ≠ Point.place k j)
    (g : Point.group k j) (hg : g.val ∈ inertia j.1.val) : η S (Point.map k j g) = 1 :=
  signed_one false ((B).order (vertex u v S)) _
    (unramified_at j (F.χ (R S)) (outside_ram F (R S) _ w away) g hg)

end QACorner.Rows
#print axioms QACorner.Rows.match_at
#print axioms QACorner.Rows.unramified_at
#print axioms QACorner.Rows.reserved
#print axioms QACorner.Rows.omitted
