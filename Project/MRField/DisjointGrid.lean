import MRField.SiteSupport

/-!
# Separation already holds at the first nontrivial subextension

For prime-power degree, a common nontrivial field would force the
order-p power of the first marking to be a power of the second.
A selected prime where the markings differ rules this out.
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

namespace Experiment
open Symbols Finset
open scoped BigOperators
variable (e : Experiment s c E x U a b i J ε) {I : Type} [Fintype I]

variable {l : ℕ}

namespace Axes
variable {e} (r : e.Axes l)

variable {v : r.Rest} {α : r.Outside → (Arch.number k)ˣ} {y : r.Readings}

namespace Panel
variable {r} {P : e.Vector → Prop} (F : r.Panel P) {u j : Fin l}

variable {M : ℕ} {Γ : Type} {τ : ℝ}

namespace Rectangle
variable {F} {f : F.Vertex → Γ} (B : F.Rectangle M f)

theorem layer_inertia (w : Fin l → Fin M) (j : Fin l) {q : ℕ} (hd : ¬ n ∣ q) :
    reading (B.site j (w j)) (Arch.idele k (B.char w ^ q)) ≠ 1 := by
  rw [map_pow,map_pow]
  intro he
  apply hd
  rw [← B.inertia_order w j]
  exact orderOf_dvd_of_pow_eq_one he

theorem trivial_intersection {F : r.Panel e.event} {f : F.Vertex → Γ}
    (B : F.Rectangle M f) (hn : n = p^(m+1)) {w v : Fin l → Fin M}
    (hne : w ≠ v) :
    (B.char w).cut ⊓ (B.char v).cut = ⊥ := by
  by_contra bad
  have hw : orderOf (B.char w) = p^(m+1) := (B.hit w).1.1.trans hn
  have h := ((B.char v).contains ((B.char w).cut ⊓ (B.char v).cut)).mp inf_le_right
  obtain ⟨q,hq⟩ := (CFT.Char.ker_le_iff_pow ..).mp
    (h.trans (power_kills hp.out bad hw inf_le_left))
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hd : ¬ n ∣ p^m := by
    rw [hn]
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.out.pos _)
      (pow_lt_pow_right₀ hp.out.one_lt (Nat.lt_succ_self _))
  apply B.layer_inertia w j hd
  rw [← hq,map_pow,map_pow,B.away v j (w j) hj.symm,one_pow]

theorem lower_intersection {F : r.Panel e.event} {f : F.Vertex → Γ}
    (B : F.Rectangle M f) (hn : n = p^(m+1)) {w v : Fin l → Fin M}
    (hne : w ≠ v) (a b : ℕ) :
    (B.char w ^ a).cut ⊓ (B.char v ^ b).cut = ⊥ := by
  apply le_bot_iff.mp
  rw [← B.trivial_intersection hn hne]
  exact inf_le_inf ((Character.power _ _).mpr ⟨a,rfl⟩) ((Character.power _ _).mpr ⟨b,rfl⟩)

end Rectangle
end Panel
end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.Rectangle.lower_intersection
