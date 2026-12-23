import MRField.ReadAvoid
import OAI.NumberTheory.Transcendence.Arith.Relative

/-!
# Adjoining a finite family of radicals to an auxiliary field

The pointwise stabilizer is normal because the set includes every root.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Auxiliary
open Local Place Finset IntermediateField Frobenius
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n : ℕ} [NeZero n] {F : Finset Kˣ} {r : Nat.Primes}

def roots (n : ℕ) (F : Finset Kˣ) : Finset qbar :=
  F.biUnion fun t => (Polynomial.nthRoots n (inclQbar K t)).toFinset

theorem root_iff {x : qbar} :
    x ∈ roots n F ↔ ∃ t ∈ F, x^n = inclQbar K t := by
  simp only [roots,mem_biUnion,Multiset.mem_toFinset,Polynomial.mem_nthRoots (NeZero.pos n)]

theorem stable (g : GK K) {x : qbar} (h : x ∈ roots n F) :
    g.val x ∈ roots n F := by
  obtain ⟨t,ht,he⟩ := root_iff.mp h
  exact root_iff.mpr ⟨t,ht,by rw [← map_pow,he,apply_inclQbar]⟩

def fixes (n : ℕ) (F : Finset Kˣ) : Subgroup (GK K) where
  carrier := {g | ∀ x ∈ roots n F, g.val x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' {g h} hg hh x hx := by
    change g.val (h.val x) = x
    rw [hh x hx,hg x hx]
  inv_mem' {g} hg x hx := by
    change g.val.symm x = x
    exact g.val.symm_apply_eq.mpr (hg x hx).symm

instance : (fixes n F).Normal where
  conj_mem g hg h := by
    intro x hx
    change h.val (g.val (h.val.symm x)) = x
    have e : h.val.symm x ∈ roots n F := stable h⁻¹ hx
    rw [show g.val (h.val.symm x) = h.val.symm x from hg _ e,h.val.apply_symm_apply]

open scoped Topology

theorem open_fixes : IsOpen (fixes n F : Set (GK K)) := by
  apply (fixes n F).isOpen_of_mem_nhds (g := 1)
  change ∀ᶠ g : GK K in 𝓝 1, ∀ x ∈ roots n F, g.val x = x
  apply (eventually_all_finset _).mpr
  intro x _
  exact (continuous_subtype_val.tendsto (1 : GK K)).eventually
    (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) _)

theorem base (h : K ≤ M) [(GKrel K M).Normal] (n : ℕ) [NeZero n] (F : Finset Kˣ) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ M ≤ L ∧
      (GKrel K L).Normal ∧ GKrel K L = GKrel K M ⊓ fixes n F := by
  obtain ⟨L,hL,hk,he⟩ := exists_GKrel_eq (GKrel K M ⊓ fixes n F)
    (isOpen_GKrel.inter open_fixes)
  refine ⟨L,hL,(GKrel_le_iff hk).mp ?_,?_,he⟩
  · rw [he]
    exact inf_le_left
  · rw [he]
    infer_instance

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.base
