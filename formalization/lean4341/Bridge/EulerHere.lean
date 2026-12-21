import Bridge.UnitDefect
import Bridge.LocalPrime

/-!
# Local Euler characteristic at the coefficient prime

The first result covers any finite representation of order prime to p.
The second applies to every plane for odd p, using the graded inertia
argument on the irreducible constituents and additivity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ECPoints.Local.Classes
open OAI.NumberTheory.Transcendence Arith LocalCoh Arith.Local Modularity.Def Modularity.Def.LocalEP
open Representation Function Module

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
  [Finite V] {μ : Representation (ZMod p) (GQp p) V}
local notation "k" => ZMod p
local notation "G" => GQp p
local notation "W" => Module.Dual k V

theorem degree (p : ℕ) [Fact p.Prime] : (whole p).deg = 1 := by
  have h : (whole p).σ.range = ⊤ :=
    MonoidHom.range_eq_top.mpr (fun g => ⟨g,rfl⟩)
  rw [Base.deg,h,Subgroup.index_top]

theorem open_formula (lc : IsLocallyConstant μ)
    (N : Subgroup G) [N.Normal] (op : IsOpen (N : Set G))
    (tr : N ≤ μ.ker) (t : N ≤ (tate p).ker) (hi : ¬ p ∣ N.index) : D 1 μ = 0 := by
  let F := Euler.twists N (tate p) tr t
  have eq : finrank k (IntertwiningMap F.ρ F.ν) =
      finrank k F.ρ.invariants + finrank k W +
        finrank k (IntertwiningMap F.ρ (QuotientGroup.lift N (tate p) t)) := by
    have : Finite W := Finite.of_injective (fun l : W => (l : V → k)) DFunLike.coe_injective
    exact dimension N op t F.ρ hi
  have h₂ : finrank k (H μ) = finrank k F.ρ.invariants :=
    (top_dim (whole p) SESUpgrade.assemblyStep lc).trans (Euler.fixedDual F).finrank_eq.symm
  rw [← (Euler.evalEquiv F t lc).finrank_eq,← h₂,Subspace.dual_finrank_eq] at eq
  have := finiteZ (whole p) lc
  have hr := LinearMap.finrank_range_add_finrank_ker (K := k) (V := ↥(Z μ))
    (V₂ := IntertwiningMap F.ρ F.ν) (Euler.readings F tr)
  rw [LinearMap.range_eq_top.mpr (Euler.readings_onto F tr op hi),finrank_top,
    Euler.readings_ker F tr hi lc] at hr
  have hd := (Euler.delta lc).finrank_range_add_finrank_ker
  rw [D]
  push_cast
  omega

omit [Finite V] in
theorem joint_index (hi : ¬ p ∣ μ.ker.index) :
    ¬ p ∣ (μ.ker ⊓ (tate p).ker).index := by
  have ht : ¬ p ∣ (tate p).ker.index := by simpa using Euler.index (tate p) (tate p)
  rw [← Subgroup.relIndex_mul_index (show μ.ker ⊓ (tate p).ker ≤ μ.ker from inf_le_left),
    Subgroup.inf_relIndex_left]
  intro h
  exact ht (((Fact.out : p.Prime).dvd_mul.mp h).resolve_right hi |>.trans
    ((tate p).ker.relIndex_dvd_index_of_normal μ.ker))

theorem coprime (lc : IsLocallyConstant μ) (hi : ¬ p ∣ μ.ker.index) :
    D 1 μ = 0 :=
  open_formula lc _ ((op_ker lc).inter (op_ker (whole p).lc_T))
    inf_le_left inf_le_right (joint_index hi)

def atSelf (p : ℕ) [Fact p.Prime] : FieldBase p p (GQp p) := ⟨whole p⟩

theorem deg_self (p : ℕ) [Fact p.Prime] : (atSelf p).deg = 1 := by
  simp [FieldBase.deg,atSelf,degree]

theorem character (α : Representation k G k) (lc : IsLocallyConstant α) :
    D (atSelf p).deg α = 0 := by
  rw [deg_self]
  exact coprime lc (by simpa using Euler.index α α)

theorem plane (odd : Odd p) (lc : IsLocallyConstant μ) (d : finrank k V = 2) :
    D (atSelf p).deg μ = 0 := by
  refine Euler.by_constituents (atSelf p) character lc d fun hi => ?_
  rw [deg_self]
  exact coprime lc (Euler.rank_two_prime_to_p (atSelf p) odd lc d hi)

end ECPoints.Local.Classes

#print axioms ECPoints.Local.Classes.open_formula
#print axioms ECPoints.Local.Classes.coprime
#print axioms ECPoints.Local.Classes.plane
