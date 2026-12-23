import MRField.HighProduct
import MRField.FilteredCounts
import MRField.SplitGraph

/-! # The top ramification order survives on inertia at every projected level -/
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
open Ambient Orbit
variable {s' : Setup h (p^(m+1))} {c' : Atom (Arch.number k) (p^(m+1)) → A}
    (e : Experiment s' c' E x U a b i J ε) (hj : Sum.inr (j,none) ∈ e.T)
    {d l : ℕ} (hd : d < m+1) (V : SAV.AbVar k)
local notation "slots" => e.Retained (e.entry hj)
local notation "pairs" => e.Decorated (e.entry hj)
local notation "q₀" => p^(m+1)

theorem inertia_full (χ : Character k) (v : Marked)
    (hχ : orderOf χ = p^(d+1))
    (hu : orderOf (reading (Ambient.site k v) (Arch.idele k χ)) = p^(d+1)) :
    (quietAt k v).map (Character.rotation hχ) = ⊤ := by
  let S := (quietAt k v).map (Character.rotation hχ)
  have hd : p^(d+1) ∣ Nat.card S := by
    refine dvd_trans (dvd_of_eq hu.symm) ?_
    apply orderOf_dvd_of_pow_eq_one
    rw [← silent_power χ (Ambient.site k v),unramified_at]
    intro t ht
    rw [Char.mem_ker,Char.pow_apply]
    let w : S := ⟨Character.rotation hχ t,t,ht,rfl⟩
    exact congrArg (fun z : S => (z.val.val : qbar))
      (show w ^ Nat.card S = 1 from pow_card_eq_one')
  apply Subgroup.eq_top_of_card_eq
  refine le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective) ?_
  rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity]
  exact Nat.le_of_dvd Nat.card_pos hd

theorem projected_full (χ : Character k) (v : Marked)
    (hc : orderOf χ = p^(m+1))
    (hu : orderOf (reading (Ambient.site k v) (Arch.idele k χ)) = p^(m+1)) (b : Bool) :
    primitiveAt k (signed (Character.rotation (projected_order χ hc hd)) b) v := by
  have hh : orderOf (reading (Ambient.site k v) (Arch.idele k (submark p (m+1) d χ))) =
      p^(d+1) := by
    let f := (reading (Ambient.site k v)).comp (Arch.idele k).toMonoidHom
    let n := m+1-(d+1)
    have he : orderOf (f χ) = p^n * p^(d+1) := by
      rw [← pow_add,show n+(d+1) = m+1 by unfold n; omega]
      exact hu
    change orderOf (f (χ ^ (p^n))) = _
    rw [map_pow f,orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero)
      (show p^n ∣ orderOf (f χ) from ⟨_,he⟩),he,Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]
  let φ := Character.rotation (projected_order χ hc hd)
  have ht : (quietAt k v).map φ = ⊤ := inertia_full _ v _ hh
  have all (u : Indices p d) : ∃ t ∈ quietAt k v, φ t = u :=
    show u ∈ (quietAt k v).map φ from ht.symm ▸ Subgroup.mem_top u
  cases b
  · exact all _
  obtain ⟨t,ht,he⟩ := all (generator (p^(d+1)))
  exact ⟨t,ht,congrArg Inv.inv he⟩

theorem main_primitive (μ : Places k (p^(m+1))) (hn : 1 < p^(m+1))
    (z : ∀ u, pairs u) (u : slots)
    (hu : e.mainSlot (e.entry hj) u = true) (b : Bool) :
    primitiveAt k (signed (e.localModel hj hd hn z) b) (e.point hj μ z u) := by
  have hf : fresh Auxiliary.split u.val.val := of_decide_eq_true hu
  have hm := kind_at (s := s') (c := c') (i := i) (j := ordinal u.val.val)
    (w := (z u).1.val) (zero_lt_one.trans_le e.scale.lower) ((z u).1.prop.1.trans (recover hf).symm)
  let x := e.withLabels hj hn z
  apply projected_full hd (e.character x) _ (e.exact_order x hj) _ b
  have he : Ambient.site k (e.point hj μ z u) = e.site x u.val := by
    unfold x site
    rw [e.with_at hj hn z u]
    exact μ.atPoint _
  rw [he,e.unit_read x u.val]
  exact (congrArg (fun z : e.Slot u.val => orderOf z.val.2.val.val) (e.with_at hj hn z u)).trans hm.2.2.2

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.main_primitive
