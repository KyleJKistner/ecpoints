import MRField.StableQuotient

/-!
# Coefficient levels on a changed lattice
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace MRField.Isogeny.Kernel
open SAV MRField
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  {ρ : DiscreteAction G M} {D : AddMonoid.End M} {l : ℕ}
  (N : Isogeny.Kernel ρ D l)

theorem param_surj (hd : Function.Surjective D) : Function.Surjective N.parameter := by
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C y
  obtain ⟨x,rfl⟩ := hd x
  exact ⟨N.q x,rfl⟩

theorem param_card (hd : Function.Surjective D) (hfin : Finite (level D l)) :
    Nat.card N.parameter.ker = Nat.card D.ker := by
  have hker : Finite N.q.ker := by
    rw [q,QuotientAddGroup.ker_mk']
    exact Finite.of_injective (Set.inclusion N.killed) (Set.inclusion_injective _)
  apply mul_left_cancel₀ (show Nat.card N.q.ker ≠ 0 from Nat.card_pos.ne')
  exact (card_ker_comp N.q N.parameter (QuotientAddGroup.mk'_surjective N.C)).symm.trans
    ((card_ker_comp D N.q hd).trans (mul_comm _ _))

theorem levels_card (hd : Function.Surjective D) (hfin : Finite (level D l)) (n : ℕ) :
    Nat.card (level N.parameter n) = Nat.card (level D n) := by
  rw [level.size _ _ (N.param_surj hd),level.size _ _ hd,N.param_card hd hfin]

theorem param_power (n : ℕ) (x : M) :
    (N.parameter^n) (N.q x) = N.q ((D^n) x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih => rw [pow_succ',pow_succ' D n,end_mul,end_mul,ih,N.forward]

theorem lift_level {n b : ℕ} (hb : l + n ≤ b)
    {y : N.Space} (hy : y ∈ level N.parameter n) :
    ∃ x ∈ level D b, N.q x = y := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C y
  refine ⟨x,level.mono _ hb ?_,rfl⟩
  rw [level.mem,pow_add,end_mul]
  apply N.killed
  rw [← QuotientAddGroup.ker_mk' N.C]
  change N.q ((D^n) x) = 0
  rw [← N.param_power]
  exact hy

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.levels_card
#print axioms MRField.Isogeny.Kernel.lift_level
