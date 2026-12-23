import MRField.Release.QAInterpCutInertia

/-! Local precision for a cochain in a saturated constituent after a change of lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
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
  {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
  {ρ : SAV.GK k →* Module.End (Coeff.O p t) V}
  {z : Finset (Fin l) → SAV.GK k → V} {shift : V}

variable {T : Cut (matrixGrid F j ht Y) u v side ρ z shift j J'}
  {inc : V →ₗ[Coeff.O p t] Trace A p t} (onT : T.OnTrace inc)
  (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
  (B H : Finset (Fin l)) {y : SAV.GK k → V}
local notation "π" => Coeff.pi p t
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => shifted G₀ u v (actSign p t side) ρ z shift
local notation "Z" => fun S => F.corner Y (QAInterp.vertex u v S)
local notation "φ" => atVertex G₀ u v side B
theorem Marked.vanish {i : Fin l} {a : Fin M} {τ : SAV.GK k} {w : Dig π n V}
    (mark : T.Marked i a τ w) (hh : B ∪ H ⊂ D) (hy : diff X B H = π^#H • y)
    (hi : i ∉ H) (ha : QAInterp.vertex u v B i ≠ a) : y τ = 0 := by
  apply T.reg (#H)
  have eq : π^#H • y τ = diff X B H τ := congrFun hy.symm _
  dsimp only
  rw [smul_zero,eq,diff,Finset.sum_apply]
  refine sum_eq_zero fun S hS => ?_
  have sub := mem_powerset.mp hS
  have ne : vertex u v (B ∪ S) i ≠ a := by
    simpa only [vertex,mem_union,notMem_mono sub hi,or_false] using ha
  obtain ⟨one,hz⟩ := mark.omitted (B ∪ S) (Finset.ssubset_of_subset_of_ssubset
    (union_subset subset_union_left (sub.trans subset_union_right)) hh) ne
  have he : X (B ∪ S) τ = 0 := by
    change π • z (B ∪ S) τ - scalar p t (rot G₀ u v (actSign p t side) (B ∪ S) τ) •
      ρ τ shift + shift = 0
    rw [mark.fixed,hz,smul_zero,one,map_one,one_smul,zero_sub,neg_add_cancel]
  rw [Pi.smul_apply,he,smul_zero]

variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P] (E : ByOption F)
    (reserve : bad A p ⊆ s.S) (ok : NormalOptions F ht E)
    (sub : P →ₗ[Coeff.O p t] V) (inj : Function.Injective sub)
    (inside : ∀ z : V, Coeff.pi p t ^ b₀ • z ∈ LinearMap.range sub)
    (field : TrivialAt A (p^d) K) (enough : 1+b₀ ≤ d)
    (ρ' : SAV.GK k →* Module.End (Coeff.O p t) P)
    (stable : ∀ g x, sub (ρ' g x) = ρ g (sub x))
local notation "τ" => optionMark F E Y
include onT same reserve ok inj inside field enough stable

theorem OnTrace.scaled_graph (hh : B ∪ H ⊂ D) (hy : diff X B H = π^#H • y)
    (w : SAV.GK k → P) (scaled : ∀ g, y g = π^h₀ • sub (w g))
    (i : Fin l) (hi : i ∉ H) (a : Fin M) (ha : QAInterp.vertex u v B i = a)
    (high : w (τ i a) ∈ multiples π q P)
    (g : SAV.GK k) (hg : g ∈ dec (E i (Y i a)) (F.prime (Y i a))) :
    w g ∈ multiples π q P := by
  have graph := onT.on_graph same B H E reserve ok hh hy i hi a ha g hg
  have triv (x : V) : ρ g x - x ∈ multiples π d V := by
    apply onT.reflects
    rw [map_sub,onT.equivariant]
    exact split_action F field (Y i a) (E i (Y i a)) g hg (inc x)
  refine Scaled.graph_close (d := 0) (LinearMap.id : V →ₗ[Coeff.O p t] V)
    sub T.reg inj (ρ g) (ρ g) (ρ' g) (fun _ => rfl) (stable g)
    (fun x => ⟨π^0 • x,rfl⟩) inside (by simpa using enough) triv
    (digit (rot G₀ u v (actSign p t side) B g)) (multiplier p t side)
    (x := y (τ i a)) (y := y g) (scaled _) (scaled g) ?_ high
  rw [digit_eq]
  exact graph

end QAInterp.Cut
#print axioms QAInterp.Cut.Marked.vanish
#print axioms QAInterp.Cut.OnTrace.scaled_graph
