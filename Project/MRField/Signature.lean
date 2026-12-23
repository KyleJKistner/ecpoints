import MRField.Reserve

/-!
# The finite data controlling the components at S

It suffices to evaluate at representatives of the S-units modulo
n-th powers. The argument also works at primes of smaller inertia order.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place Idele
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
  {S D : Finset (FinPlace K)} {v : FinPlace K}

variable {u : Set Nat.Primes} {ψ : Hecke K} {x : Idele K}

theorem unit_reps (K : Type) [Field K] [NumberField K] (hu : u.Finite) (hn : n ≠ 0) :
    ∃ E : Finset (SUnits K u), ∀ a : SUnits K u, ∃ e ∈ E, ∃ b : SUnits K u, a = e*b^n := by
  have : Finite (places K u) := places_finite hu
  have : Group.FG (SUnits K u) :=
    GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)
  let N := powers (SUnits K u) n
  have : N.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hn
  let f := QuotientGroup.mk' N
  let r : SUnits K u ⧸ N → SUnits K u := Function.surjInv (QuotientGroup.mk'_surjective N)
  have hs : Function.RightInverse r f := Function.rightInverse_surjInv _
  have hh : (Set.range r).Finite := Set.finite_range _
  refine ⟨hh.toFinset,fun a => ?_⟩
  have ha : a / r (f a) ∈ N := QuotientGroup.eq_iff_div_mem.mp (hs (f a)).symm
  obtain ⟨b,hb⟩ := ha
  exact ⟨r (f a),hh.mem_toFinset.mpr ⟨_,rfl⟩,b,
    by change b^n = _ at hb; rw [hb,mul_div_cancel]⟩

def isUnitAt (v : FinPlace K) (x : Kˣ) : Prop :=
  diag x v.place ∈ v.place.subgroup

theorem at_out (hr : Reserve n S u) (hv : v ∉ S) (x : SUnits K u) :
    isUnitAt v x.val :=
  mem_level.mp ((diag_mem_restricted _ _).mpr x.property) _ (hr.out hv)

/-- The residue-character reading at a global element.
The convention away from units is irrelevant in every use below. -/
def symbol (a : Letter n v) (x : Kˣ) : qbar :=
  if h : isUnitAt v x then a.val.val ⟨diag x v.place,h⟩ else 0

theorem symbol_of_unit (a : Letter n v) {x : Kˣ} (h : isUnitAt v x) :
    symbol a x = a.val.val ⟨diag x v.place,h⟩ := dite_eq_left h

theorem symbol_one (hr : Reserve n S u) (hv : v ∉ S)
    {a : Letter n v} (hψ : ψ ∈ allowed (insert v S) n)
    (he : reading v ψ = a.val.val) (x : SUnits K u) :
    ψ (part S (diag x.val)) * symbol a x.val = 1 := by
  have hd : diag x.val ∈ level (region S) := by
    rw [hr.region_eq]
    exact (diag_mem_restricted _ _).mpr x.property
  have ht := one_outside hv hψ hd
  rw [Hecke.apply_diag,he] at ht
  rw [symbol_of_unit a (at_out hr hv x)]
  exact ht.symm

theorem same_reps
    {E : Finset (SUnits K u)} (hE : ∀ a : SUnits K u, ∃ e ∈ E, ∃ b : SUnits K u, a = e*b^n)
    {φ : Hecke K} (hψ : ψ^n = 1) (hφ : φ^n = 1)
    (he : ∀ e ∈ E, ψ (part S (diag e.val)) = φ (part S (diag e.val))) :
    ∀ x : Kˣ, x ∈ SUnits K u → ψ (part S (diag x)) = φ (part S (diag x)) := by
  intro x hx
  obtain ⟨e,he',b,hb⟩ := hE ⟨x,hx⟩
  have eq : x = e.val*b.val^n := congrArg Subtype.val hb
  simp only [eq,map_mul,map_pow,he e he',← Hecke.pow_apply,hψ,hφ,Hecke.one_apply]

end Ray
end MRField
#print axioms MRField.Ray.symbol_one
