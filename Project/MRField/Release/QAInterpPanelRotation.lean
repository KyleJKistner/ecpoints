import MRField.Release.QAInterpRotation

/-! Active rotation on every option from the single-prime marking and the splitting field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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
local notation "π" => Coeff.pi p t
local notation "G₀" => matrixGrid F j ht Y
local notation "Z" => fun S => F.corner Y (QAInterp.vertex u v S)
variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P] (E : ByOption F)
    (reserve : bad A p ⊆ s.S) (ok : NormalOptions F ht E)
    (sub : P →ₗ[Coeff.O p t] V) (inj : Function.Injective sub)
    (inside : ∀ z : V, Coeff.pi p t ^ b₀ • z ∈ LinearMap.range sub)
    (field : TrivialAt A (p^d) K) (enough : 1+b₀ ≤ d)
    (ρ' : SAV.GK k →* Module.End (Coeff.O p t) P)
    (stable : ∀ g x, sub (ρ' g x) = ρ g (sub x))
local notation "τ" => optionMark F E Y
variable {G : Type} [Group G] (σ : G →* SAV.GK k) (a₀ : G)

include onT inj inside field enough stable in
theorem OnTrace.split (i : Fin l) (a : Fin M)
    (loc : ∀ g, σ g ∈ dec (E i (Y i a)) (F.prime (Y i a))) (g : G) (x : P) :
    ρ' (σ g) x - x ∈ multiples π 1 P := by
  have triv (z : V) : ρ (σ g) z - z ∈ multiples π d V := by
    apply onT.reflects
    rw [map_sub,onT.equivariant]
    exact split_action F field (Y i a) (E i (Y i a)) (σ g) (loc g) (inc z)
  exact projected_trivial (d := 0) T.reg (LinearMap.id : V →ₗ[Coeff.O p t] V) sub inj
    (fun z => ⟨π^0 • z,rfl⟩) inside (ρ (σ g)) (ρ (σ g)) (ρ' (σ g))
    (fun _ => rfl) (stable _) (by simpa using enough) triv x

include onT reserve ok inj inside field enough stable in
theorem OnTrace.option_rotation (B : Finset (Fin l)) (i : Fin l) (a : Fin M)
    (ha : QAInterp.vertex u v B i = a)
    (loc : ∀ g, σ g ∈ dec (E i (Y i a)) (F.prime (Y i a))) (chosen : σ a₀ = τ i a) :
    Nonempty (QACorner.Rotation π a₀
      (localPoint (inc.comp sub) σ (atVertex G₀ u v side B))) := by
  subst a
  let w := F.prime ((Z B) i)
  let marks := E i ((Z B) i)
  have safe : Safe A p w.resPrime :=
    safe_out A (fun h => F.outside ((Z B) i) (reserve h))
  have htau : Arch.group k (σ a₀) ∈ inertiaAt (Arch.number k) (marks.emb w) := by
    rw [chosen]
    exact marks.inside w
  refine ⟨pointRotation (inc.comp sub) (atVertex G₀ u v side B) σ a₀ side ρ'
    (onT.inj.comp inj) ?_
    (onT.split E sub inj inside field enough ρ' stable σ i _ loc)
    ?_ (safe (marks.emb w) _ htau) ?_⟩
  · intro g x
    rw [LinearMap.comp_apply,stable,onT.equivariant]
    rfl
  · rw [chosen]
    exact congrArg (actSign p t side) (active_rotation F ht (Z B) i marks (ok i _))
  · intro g
    apply safe (marks.emb w)
    rw [map_mul σ,map_inv σ,map_mul σ,map_mul σ]
    have decg : σ g ∈ dec marks w := loc g
    exact comm_mark decg htau

end QAInterp.Cut
#print axioms QAInterp.Cut.OnTrace.split
#print axioms QAInterp.Cut.OnTrace.option_rotation
