import MRField.Release.QACornerLocalChar

/-! # A full-order inertia value from the actual panel character

At the active option, the p^m power of the Hecke character still
ramifies. Every inertia witness for that power remains a generator
in all the projected layers.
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
local notation "R" => row F Y u v

theorem ramified (w : F.Vertex) (a : Fin l) (q : Point)
    (ha : Point.place k q = F.prime (w a)) :
    ∃ g : Point.group k q, g.val ∈ inertia q.1.val ∧ F.χ w (Point.map k q g) ^ (p^m) ≠ 1 := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  by_contra! h
  have hu : (Arch.idele k (F.χ w ^ (p^m))).Unramified (Point.place k q) := by
    apply (Match.unramified_iff q.2 (GalChar.match_hecke (Arch.marks k (F.χ w ^ (p^m))))).mpr
    intro g hg
    change (F.χ w ^ (p^m)) (Point.map k q g) = 1
    rw [Char.pow_apply,h g hg]
  have e := (Ray.silent (v := Point.place k q)).mpr
    (show Point.place k q ∉ Cond.ram (Arch.idele k (F.χ w ^ (p^m))) from
      fun h => (Cond.mem_ram _ _).mp h hu)
  rw [map_pow,map_pow,ha] at e
  have le := Nat.le_of_dvd (pow_pos hp.out.pos m) (orderOf_dvd_of_pow_eq_one e)
  rw [full_read F a w] at le
  exact (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self m)).not_ge le

include ht in
omit [NumberField k] in
theorem layer_generator {χ : Character k} (ho : orderOf (submark p (m+1) t χ) = p^(t+1))
    (g : SAV.GK k) (nontriv : χ g ^ (p^m) ≠ 1) :
    orderOf (Character.rotation ho g) = p^(t+1) := by
  have annih : (Character.rotation ho g) ^ (p^(t+1)) = 1 :=
    Subtype.ext ((mem_rootsOfUnity _ _).mp (Character.rotation ho g).property)
  obtain ⟨j,hj,eq⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one annih)
  by_cases e : j = t+1
  · rw [eq,e]
  have small : (Character.rotation ho g) ^ (p^t) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by rw [eq]; exact pow_dvd_pow p (by omega))
  apply False.elim
  apply nontriv
  have hs := (Character.smaller_ker ho (p^t) g).mp small
  rw [Char.mem_ker,submark,Char.pow_apply,Char.pow_apply,← pow_mul,← pow_add,
    show m+1-(t+1)+t = m by omega] at hs
  exact hs

theorem generator_at (S : Finset (Fin l)) (a : Fin l) (q : Point)
    (ha : Point.place k q = F.prime (R S a)) :
    ∃ g : Point.group k q, g.val ∈ inertia q.1.val ∧ orderOf (η S (Point.map k q g)) = p^(t+1) := by
  obtain ⟨g,hg,he⟩ := ramified F (R S) a q ha
  exact ⟨g,hg,layer_generator ht ((B).order (vertex u v S)) _ he⟩

end QACorner.Rows
#print axioms QACorner.Rows.ramified
#print axioms QACorner.Rows.layer_generator
#print axioms QACorner.Rows.generator_at
