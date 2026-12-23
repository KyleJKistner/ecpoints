import MRField.Release.QAInterpCutBoundary

/-! Common local tests and exact graphs on the unvaried options of a proper face. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
namespace QAInterp.Cut.OnTrace
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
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
include onT same

theorem panel_conditions (marks : Marks k) (hh : B ∪ H ⊂ D)
    (hy : diff X B H = π^#H • y) :
    (fun g => inc (y g)) ∈ conditions A (faceSupport F Y u v marks B H)
        (faceAction F j ht side Y u v B H) := by
  have common : ∀ S ⊆ H, F.color (Z (B ∪ S)) = F.color (Z B) := by
    intro S hs
    exact (same _ (Finset.ssubset_of_subset_of_ssubset
      (union_subset subset_union_left (hs.trans subset_union_right)) hh)).trans
      (same _ (Finset.ssubset_of_subset_of_ssubset subset_union_left hh)).symm
  refine onT.divided _ _ B H hh ?_ hy
  intro S hs w g hg
  exact signed_eq side ((G₀).order _) ((G₀).order _) g
    (agree_on_face F Y u v marks B H common S hs w g hg)

theorem on_graph (E : ByOption F) (reserve : bad A p ⊆ s.S) (ok : NormalOptions F ht E)
    (hh : B ∪ H ⊂ D) (hy : diff X B H = π^#H • y)
    (i : Fin l) (hi : i ∉ H) (a : Fin M) (ha : QAInterp.vertex u v B i = a)
    (g : SAV.GK k) (hg : g ∈ dec (E i (Y i a)) (F.prime (Y i a))) :
    π • y g = multiplier p t side •
      (base G₀ u v (actSign p t side) ρ B g (y (optionMark F E Y i a)) -
        y (optionMark F E Y i a)) := by
  subst a
  let marks := E i ((Z B) i)
  have hs : Safe A p (F.prime ((Z B) i)).resPrime :=
    safe_out A (fun h => F.outside ((Z B) i) (reserve h))
  have hc : BoundaryAt A φ marks (F.prime ((Z B) i)) (fun g => inc (y g)) := by
    intro q
    exact (onT.panel_conditions same B H marks hh hy q).2 ⟨_,.inr ⟨i,hi,rfl⟩⟩
  have eq := hc.graph hs hg (marks.inside _)
  have htau : (φ (marks.τ (F.prime ((Z B) i))))⁻¹ = actSign p t side (generator (p^(t+1))) :=
    congrArg (actSign p t side) (active_rotation F ht (Z B) i marks (ok i _))
  rw [htau] at eq
  apply onT.inj
  rw [map_smul,map_smul,map_sub]
  simp only [base,LinearMap.smul_apply,map_smul,onT.equivariant]
  exact graph_multiplier (p := p) (t := t) (T := Trace A p t) side (inc (y g)) _ eq

end QAInterp.Cut.OnTrace
#print axioms QAInterp.Cut.OnTrace.panel_conditions
#print axioms QAInterp.Cut.OnTrace.on_graph
