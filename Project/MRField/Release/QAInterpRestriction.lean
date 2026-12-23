import MRField.Release.QAInterpGraphScale

/-! Restriction of the divided coefficient of a face at any unvaried
option. Absence kills the original inertia value exactly. Presence
propagates its precision to the whole decomposition group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d q b₀ h₀ : ℕ}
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

include hit reserve in
theorem face_omitted (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (hy : diff X B H = Coeff.pi p t ^ #H • y)
    (i : Fin l) (hi : i ∉ H) (a : Fin M) (ha : vertex u v B i ≠ a) :
    y (τ i a) = 0 := by
  apply regular_tate p t (Geom A) (#H)
  have eq : Coeff.pi p t ^ #H • y (τ i a) = diff X B H (τ i a) := congrFun hy.symm _
  dsimp only
  rw [smul_zero,eq,diff,Finset.sum_apply]
  refine sum_eq_zero fun S hS => ?_
  have sub := mem_powerset.mp hS
  have ne : vertex u v (B ∪ S) i ≠ a := by
    simpa only [vertex,mem_union,notMem_mono sub hi,or_false] using ha
  have hz := omitted_site F j ht side E Y u v c₀ reserve apart _ (hit S sub) i a ne
  rw [Pi.smul_apply,hz,smul_zero]

include reserve ok hit common in
theorem trace_close (field : TrivialAt A (p^n) K) (hn : 1 ≤ n)
    (hy : diff X B H = Coeff.pi p t ^ #H • y)
    (i : Fin l) (hi : i ∉ H) (a : Fin M) (ha : vertex u v B i = a)
    (high : y (τ i a) ∈ multiples (Coeff.pi p t) q (Trace A p t))
    (g : SAV.GK k) (hg : g ∈ dec (E i (Y i a)) (F.prime (Y i a))) :
    y g ∈ multiples (Coeff.pi p t) q (Trace A p t) := by
  have graph := face_graph F j ht side E Y u v c₀ B H hit common reserve ok hy i hi a ha g hg
  exact graph_precision (regular_tate _ _ _)
    (base G₀ u v (actSign p t side) (actionOn A p t) B g) (multiplier p t side)
    (split_twist F field hn _ _ g hg (rot G₀ u v (actSign p t side) B g)) graph high

variable {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    (f : Trace A p t →ₗ[Coeff.O p t] V) (inc : P →ₗ[Coeff.O p t] V)
    (reg : regular (Coeff.pi p t) V) (inj : Function.Injective inc)
    (image : ∀ z : V, Coeff.pi p t ^ d • z ∈ LinearMap.range f)
    (inside : ∀ z : V, Coeff.pi p t ^ b₀ • z ∈ LinearMap.range inc)
    (field : TrivialAt A (p^n) K) (enough : d + (1+b₀) ≤ n)
    (ρ : SAV.GK k → Module.End (Coeff.O p t) V)
    (ρ' : SAV.GK k → Module.End (Coeff.O p t) P)
    (af : ∀ g x, f (actionOn A p t g x) = ρ g (f x))
    (ci : ∀ g x, inc (ρ' g x) = ρ g (inc x))

include reserve ok hit common reg inj image inside field enough af ci in
theorem scaled_close (hy : diff X B H = Coeff.pi p t ^ #H • y)
    (z : SAV.GK k → P) (scaled : ∀ g, f (y g) = Coeff.pi p t ^ h₀ • inc (z g))
    (i : Fin l) (hi : i ∉ H) (a : Fin M) (ha : vertex u v B i = a)
    (high : z (τ i a) ∈ multiples (Coeff.pi p t) q P)
    (g : SAV.GK k) (hg : g ∈ dec (E i (Y i a)) (F.prime (Y i a))) :
    z g ∈ multiples (Coeff.pi p t) q P := by
  have graph := face_graph F j ht side E Y u v c₀ B H hit common reserve ok hy i hi a ha g hg
  have triv := split_action F field (Y i a) (E i (Y i a)) g hg
  refine Scaled.graph_close f inc reg inj (actionOn A p t g) (ρ g) (ρ' g) (af g) (ci g)
    image inside enough triv (digit (rot G₀ u v (actSign p t side) B g))
      (multiplier p t side) (scaled _) (scaled g) ?_ high
  rw [digit_eq]
  exact graph

end QAInterp
#print axioms QAInterp.face_omitted
#print axioms QAInterp.trace_close
#print axioms QAInterp.scaled_close
