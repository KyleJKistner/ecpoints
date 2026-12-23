import MRField.Release.QAInterpPanelVariation

/-! The active and silent characters at the same marked place.
The on-character has exact order and the other is unramified on
the entire local inertia subgroup. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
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
variable (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "η" => atVertex G₀ u v side
local notation "W" => fun S => F.corner Y (vertex u v S)
local notation "sites" => faceSites F Y u v ∅ D
variable (marks : Marks k)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (good : ∀ w ∉ s.S, QACorner.Good.sound A p w.resPrime)
    (field : TrivialAt A (p^n) K)

theorem marked_order (S : Finset (Fin l)) (i : Fin l)
    (ok : Normalized F ht ((W S) i) marks) :
    orderOf (η S (marks.τ (F.prime ((W S) i)))) = p^(t+1) := by
  have eq : η S (marks.τ (F.prime ((W S) i))) =
      orientation p t side (generator (p^(t+1))) :=
    congrArg (orientation p t side) (active_rotation F ht (W S) i marks ok)
  rw [eq]
  cases side
  · exact generator_order _
  exact (orderOf_inv _).trans (generator_order _)

include apart in
theorem inactive (B : Finset (Fin l)) (i : Fin l) (a : Fin M) (off : vertex u v B i ≠ a)
    (g : SAV.GK k) (hg : g ∈ Ambient.inertiaRegion (marks.emb (F.prime (Y i a))) k) :
    η B g = 1 := by
  refine signed_one side ((G₀).order _) _
    (unramified_group marks _ _ (outside_ram F (W B) _ (prime_out F (Y i a)) ?_) g hg)
  intro w he
  by_cases hv : w = i
  · subst w
    exact off (apart i he)
  exact F.distinct _ _ hv he

include apart good field in
theorem active (S B : Finset (Fin l)) (i : Fin l) (a : Fin M)
    (on : vertex u v S i = a) (off : vertex u v B i ≠ a)
    (ok : Normalized F ht (Y i a) marks) :
    QACorner.Kummer.Active (r := (F.prime (Y i a)).resPrime)
      A (marks.emb (F.prime (Y i a))) n (η S) (η B) (marks.marked (F.prime (Y i a))) := by
  subst a
  let y := (W S) i
  let w := F.prime y
  refine ⟨good w (F.outside y),marks.inertial w,?_,?_,?_⟩
  · change orderOf (η S (marks.restrict w (marks.marked w))) = _
    rw [marks.value]
    exact marked_order marks S i ok
  · exact fun g => field _ (split_dec F y marks _ (marks.in_dec w g))
  exact fun g hg => inactive marks apart B i _ off _ (in_inertia (marks.emb w) g hg)

include apart good field in
theorem old_active (i : Fin l) (hi : i ∈ D) (ne : u i ≠ v i)
    (ok : Normalized F ht (Y i (u i)) marks) :
    QACorner.Kummer.Active (r := (F.prime (Y i (u i))).resPrime)
      A (marks.emb (F.prime (Y i (u i)))) n (η ∅) (η D)
        (marks.marked (F.prime (Y i (u i)))) :=
  active marks apart good field _ _ i (u i) (by simp [vertex]) (by simp [vertex,hi,ne.symm]) ok

include apart good field in
theorem new_active (i : Fin l) (hi : i ∈ D) (ne : u i ≠ v i)
    (ok : Normalized F ht (Y i (v i)) marks) :
    QACorner.Kummer.Active (r := (F.prime (Y i (v i))).resPrime)
      A (marks.emb (F.prime (Y i (v i)))) n (η D) (η ∅)
        (marks.marked (F.prime (Y i (v i)))) :=
  active marks apart good field _ _ i (v i) (by simp [vertex,hi]) (by simp [vertex,ne]) ok

end QAInterp.Cut
#print axioms QAInterp.Cut.marked_order
#print axioms QAInterp.Cut.inactive
#print axioms QAInterp.Cut.active
#print axioms QAInterp.Cut.old_active
#print axioms QAInterp.Cut.new_active
