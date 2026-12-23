import MRField.DisjointGrid

/-!
# Field and point content of a rectangle at a fixed layer

The pairwise intersection assertion concerns two fields at a time.
The whole family has prescribed multiplicative relations.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}


open SAV
variable {l M t : ℕ} {Γ : Type}

structure RankGrid (V : AbVar k) (p m t l M : ℕ) [Fact p.Prime]
    (X : ℕ) (Z : ℝ) (paint : Character k → Γ) where
  χ : (Fin l → Fin M) → Character k
  v : Fin l → Fin M → FinPlace (Arch.number k)
  factors : Fin l → Fin M → Hecke (Arch.number k)
  large : ∀ j a, Z < q (v j a)
  unique : Function.Injective (fun z : Fin l × Fin M => v z.1 z.2)
  change : ∀ w w', Arch.idele k (χ w / χ w') =
    ∏ j, factors j (w j) / factors j (w' j)
  same : ∀ (w w' : Fin l → Fin M) j, w j = w' j →
    (Arch.idele k (χ w)).component (v j (w j)).place =
    (Arch.idele k (χ w')).component (v j (w j)).place
  ramifies : ∀ w j u, v j u ∈ Cond.ram (Arch.idele k (χ w)) ↔ w j = u
  inertia : ∀ w j, orderOf (reading (v j (w j)) (Arch.idele k (χ w))) = p^(m+1)
  constant : ∀ w w', paint (χ w) = paint (χ w')
  different : Function.Injective fun w => (χ w).cut
  separate : ∀ w w', w ≠ w' → (χ w).cut ⊓ (χ w').cut = ⊥
  counted : ∀ w, (χ w).cut ∈ fields k (p^(m+1)) X
  grows : ∀ w, Growth V (χ w).cut
  layer : ∀ w, atLayer V p t (m+1) (χ w)

theorem rank_grid (V : AbVar k) (ht : t < m+1)
    {s : Setup h (p^(m+1))} {c : Atom (Arch.number k) (p^(m+1)) → A}
    {e : Experiment s c (atLayer V p t (m+1)) x U a b i J ε}
    {r : e.Axes l} {F : r.Panel e.event} (paint : Character k → Γ)
    (B : F.Rectangle M (fun z => paint (F.χ z))) {Z : ℝ} (hZ : Z ≤ U) :
    Nonempty (RankGrid V p m t l M x Z paint) := by
  refine ⟨⟨B.char,B.site,(fun j u => r.each (B.data j u)),
    fun j u => hZ.trans_lt (F.raised (B.data j u)).1,B.injection,B.change,
    (fun w w' _ he => B.same w w' he),B.support,B.inertia_order,
    (fun w w' => (B.common w w').2),B.injective_cut,
    (fun _ _ hne => B.trivial_intersection (p := p) (m := m) rfl hne),
    (fun w => (mark_iff _).mp (B.hit w).1),?_,fun w => (B.hit w).2⟩⟩
  intro w
  exact (layer_iff V (p := p) (m := m+1) (χ := B.char w) (B.hit w).1.1).mpr
    ⟨t,ht,(atLayer_iff V p t (m+1) _).mp (B.hit w).2⟩

theorem RankGrid.lower {V : AbVar k} {Z : ℝ} {paint : Character k → Γ}
    (R : RankGrid V p m t l M x Z paint) (w : Fin l → Fin M) :
    Cyclic (p^(t+1)) (submark p (m+1) t (R.χ w)).cut ∧
    Growth V (submark p (m+1) t (R.χ w)).cut := by
  obtain ⟨h,hr⟩ := (atLayer_iff V p t (m+1) (R.χ w)).mp (R.layer w)
  exact ⟨h ▸ (submark p (m+1) t (R.χ w)).property, Orbit.to_growth V h _ hr⟩

end Sampling
end MRField
#print axioms MRField.Sampling.rank_grid
#print axioms MRField.Sampling.RankGrid.lower
