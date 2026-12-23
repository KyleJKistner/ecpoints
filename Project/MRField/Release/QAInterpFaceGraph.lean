import MRField.Release.QAInterpLocalGraph
import MRField.Release.QAInterpFrobenius

/-! Exact local graph on any unvaried option of a genuine face.
Its inertia mark is normalized from the single-prime character. -/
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
  (E : ByOption F) (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (c₀ : Trace A p t)
  (B H : Finset (Fin l))
  (hit : ∀ S ⊆ H, F.favorable (F.corner Y (vertex u v (B ∪ S))))
  (common : ∀ S ⊆ H, F.color (F.corner Y (vertex u v (B ∪ S))) =
    F.color (F.corner Y (vertex u v B)))
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => panelShift F j ht side Y u v c₀
local notation "Z" => fun S => F.corner Y (vertex u v S)

variable {y : SAV.GK k → Trace A p t}
  (reserve : bad A p ⊆ s.S) (ok : NormalOptions F ht E)

local notation "φ" => atVertex G₀ u v side B
local notation "τ" => optionMark F E Y
local notation "γ" => actSign p t side (generator (p^(t+1)))

include hit common in
theorem face_boundary (hy : diff X B H = Coeff.pi p t ^ #H • y)
    (i : Fin l) (hi : i ∉ H) (D : Marks k) :
    BoundaryAt A φ D (F.prime ((Z B) i)) y := by
  have c := face_conditions F j ht side Y u v c₀ D B H hit common hy
  intro n
  exact (c n).2 ⟨_,.inr ⟨i,hi,rfl⟩⟩

theorem graph_multiplier {T : Type} [AddCommGroup T] [Module (Coeff.O p t) T]
    (x z : T) (he : (scalar p t γ - 1) • x = z) :
    Coeff.pi p t • x = multiplier p t side • z := by
  have e : multiplier p t side * (scalar p t γ - 1) = Coeff.pi p t := by
    rw [← digit_eq,add_sub_cancel_left,mul_comm, mul_assoc,digit_multiplier,mul_one]
  rw [← he,← mul_smul,e]

include reserve ok hit common in
theorem face_graph (hy : diff X B H = Coeff.pi p t ^ #H • y)
    (i : Fin l) (hi : i ∉ H) (a : Fin M) (ha : vertex u v B i = a)
    (g : SAV.GK k) (hg : g ∈ dec (E i (Y i a)) (F.prime (Y i a))) :
    Coeff.pi p t • y g = multiplier p t side •
      (base G₀ u v (actSign p t side) (actionOn A p t) B g (y (τ i a)) - y (τ i a)) := by
  subst a
  let D := E i ((Z B) i)
  have hs : Safe A p (F.prime ((Z B) i)).resPrime :=
    safe_out A (fun h => F.outside ((Z B) i) (reserve h))
  have hc := face_boundary F j ht side Y u v c₀ B H hit common hy i hi D
  have eq := hc.graph hs hg (D.inside _)
  have htau : (φ (D.τ (F.prime ((Z B) i))))⁻¹ = γ :=
    congrArg (actSign p t side) (active_rotation F ht (Z B) i D (ok i _))
  rw [htau] at eq
  exact graph_multiplier (p := p) (t := t) (T := Trace A p t) side (y g) _ eq

include reserve ok hit common in
theorem face_frobenius (hy : diff X B H = Coeff.pi p t ^ #H • y)
    (i : Fin l) (hi : i ∉ H) :
    let σ := optionFrob F E ((Z B) i)
    let t₀ := τ i (vertex u v B i)
    Coeff.pi p t • y σ = multiplier p t side •
      (base G₀ u v (actSign p t side) (actionOn A p t) B σ (y t₀) - y t₀) :=
  face_graph F j ht side E Y u v c₀ B H hit common reserve ok hy i hi _ rfl _
    (optionFrob_spec F E _).1.mem

end QAInterp
#print axioms QAInterp.face_boundary
#print axioms QAInterp.graph_multiplier
#print axioms QAInterp.face_graph
#print axioms QAInterp.face_frobenius
