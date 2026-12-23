import MRField.CompatibleGrid

/-!
# Detecting different vertices by genuinely ramified primes

Restriction to inertia at a selected prime forgets all the other
factors. A character belonging to a different choice in that direction
is unramified there, as are all of its powers.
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


theorem anchor_unit (j : Fin l) (t : Fin M) :
    reading (B.site j t) (r.anchor F.rest) = 1 := by
  have hout : B.site j t ∉ s.S := F.outside (B.data j t)
  rw [anchor,map_mul,Ray.silent.mpr (mt (@e.fixed.2 _) hout),one_mul,map_prod]
  apply prod_eq_one
  intro u _
  apply Ray.silent.mpr
  intro bad
  have hh := (s.s.ok _ (F.rest u).prop.2 (F.rest u).val.2).1.2 bad
  exact F.previous (B.data j t) u ((mem_insert.mp hh).resolve_right hout)

theorem one_site (w : Fin l → Fin M) (j : Fin l) (t : Fin M) :
    reading (B.site j t) (Arch.idele k (B.char w)) =
      reading (B.site j t) (r.each (B.data j (w j))) := by
  simp only [char,χ,character,MulEquiv.apply_symm_apply,put,Axes.assembled,
    map_mul,B.anchor_unit,one_mul,map_prod]
  rw [prod_eq_single j]
  · rfl
  · intro u _ hu
    exact Ray.silent.mpr fun hv =>
      (Cond.mem_ram _ _).mp hv (F.unramified (B.data u (w u)) (B.data j t) hu)
  · simp

theorem inertia_order (w : Fin l → Fin M) (j : Fin l) :
    orderOf (reading (B.site j (w j)) (Arch.idele k (B.char w))) = n := by
  rw [B.one_site]
  let z := B.data j (w j)
  exact (congrArg orderOf (s.s.ok _ (F.outside z) z.val.val.2).2).trans
    (kind_at (zero_lt_one.trans_le e.scale.lower) z.val.prop.1).2.2.2

theorem at_site (w : Fin l → Fin M) (j : Fin l) :
    reading (B.site j (w j)) (Arch.idele k (B.char w)) ≠ 1 := by
  rw [B.one_site]
  intro he
  let z := B.data j (w j)
  apply z.val.val.2.prop
  apply Subtype.ext
  exact (s.s.ok _ (F.outside z) z.val.val.2).2.symm.trans he

theorem away (w : Fin l → Fin M) (j : Fin l) (t : Fin M) (h : w j ≠ t) :
    reading (B.site j t) (Arch.idele k (B.char w)) = 1 := by
  rw [B.one_site]
  have hd : F.prime (B.data j (w j)) ≠ F.prime (B.data j t) :=
    fun he => h (B.apart j he)
  have hu := Auxiliary.elsewhere (s := s) (B.data j (w j)).val.val
    (F.outside (B.data j (w j))) (F.outside (B.data j t)) hd
  exact Ray.silent.mpr fun hv => (Cond.mem_ram _ _).mp hv hu

theorem support (w : Fin l → Fin M) (j : Fin l) (t : Fin M) :
    B.site j t ∈ Cond.ram (Arch.idele k (B.char w)) ↔ w j = t := by
  constructor
  · exact fun hr => Classical.byContradiction fun h => Ray.silent.mp (B.away w j t h) hr
  · rintro rfl
    exact Classical.byContradiction fun h => B.at_site w j (Ray.silent.mpr h)

theorem inclusion {w w' : Fin l → Fin M} (h : (B.char w).cut ≤ (B.char w').cut) :
    w = w' := by
  obtain ⟨q,hq⟩ := (Character.power _ _).mp h
  ext1 j
  by_contra hn
  apply B.at_site w j
  rw [← hq,map_pow,map_pow,B.away w' j (w j) (Ne.symm hn),one_pow]

theorem injective_cut : Function.Injective (fun w => (B.char w).cut) :=
  fun _ _ he => B.inclusion (le_of_eq he)

end Rectangle
end Panel
end Axes
end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.Axes.Panel.Rectangle.support
#print axioms MRField.Sampling.Experiment.Axes.Panel.Rectangle.injective_cut
