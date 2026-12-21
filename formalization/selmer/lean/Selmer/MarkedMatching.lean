import Selmer.KummerActionSwitch

/-!
# Arithmetic meaning of the local matching test
At any other prime, including p, only the action on the two roots of
unity is needed. No reduction of μ_p at p is taken.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerAction
open Boundary
variable {k F Γ S : Type*} [Field k] [Field F] [Group Γ]
  {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S}
  {v : S} {q : ℕ} {old : Finset S}

namespace MarkedRoot
variable (M : MarkedRoot D q) (C : Site D L A v q)

theorem digit (g : Γ) {a : ℕ} (act : L g M.x = M.x^a) :
    C.J.redζ ((M.η C).ψ g) = (a : C.K)^C.e :=
  (M.uniformizer C).at_power (M.reindex C) L g act

theorem zero_of_fixed (g : Γ) (fixed : L g M.x = M.x) : (M.η C).ψ g = 0 := by
  apply C.J.redζ_injective
  rw [M.digit C g (a := 1) (by rw [pow_one,fixed]),Nat.cast_one,one_pow,C.J.redζ_zero]


theorem primitive (val : Valuation C) :
    ∃ g ∈ A.inertia v, (M.η C).ψ (A.loc v g) = 1 := by
  obtain ⟨g,hg,h⟩ := val.normalized M.radical
  refine ⟨g,hg,?_⟩
  change ((M.uniformizer C).η (M.reindex C) L).ψ (A.loc v g) = 1
  rw [(M.uniformizer C).at_inertia (M.reindex C) L _ (C.inertia g hg)]
  apply D.injective
  rw [Radical.action,← h,Radical.action]
  rfl

end MarkedRoot

namespace MarkedRoots
variable {B : Places D L A old} (M : MarkedRoots B)

structure MatchAt (v : S) where
  r : ℕ
  gen : ∀ g, ∃ (n : ℕ) (a : A.D v), a ∈ A.inertia v ∧ g = A.fr v ^ n * a
  inert₀ : ∀ g ∈ A.inertia v, L (A.loc v g) M.first.x = M.first.x
  inert₁ : ∀ g ∈ A.inertia v, L (A.loc v g) M.second.x = M.second.x
  fr₀ : L (A.σ v) M.first.x = M.first.x ^ r
  fr₁ : L (A.σ v) M.second.x = M.second.x ^ r
  value : k
  match₀ : let C := B.site A.q₀ (Or.inr (Or.inl rfl))
           C.J.redζ value = (r : C.K)^C.e
  match₁ : let C := B.site A.q₁ (Or.inr (Or.inr rfl))
           C.J.redζ value = (r : C.K)^C.e


theorem match_at (h : M.MatchAt v) (g : A.D v) :
    M.right.ψ (A.loc v g) = M.left.ψ (A.loc v g) := by
  let C₀ := B.site A.q₀ (Or.inr (Or.inl rfl))
  let C₁ := B.site A.q₁ (Or.inr (Or.inr rfl))
  have h₀ : M.left.ψ (A.σ v) = h.value :=
    C₀.J.redζ_injective ((M.first.digit C₀ _ h.fr₀).trans h.match₀.symm)
  have h₁ : M.right.ψ (A.σ v) = h.value :=
    C₁.J.redζ_injective ((M.second.digit C₁ _ h.fr₁).trans h.match₁.symm)
  have powers (n : ℕ) : M.right.ψ (A.σ v ^ n) = M.left.ψ (A.σ v ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero, M.first.zero_of_fixed C₀ _ (by rw [map_one];rfl),
        M.second.zero_of_fixed C₁ _ (by rw [map_one];rfl)]
    | succ n ih => rw [pow_succ,M.right.add,M.left.add,h₀,h₁,ih]
  obtain ⟨n,a,ha,rfl⟩ := h.gen g
  rw [map_mul,map_pow,M.right.add,M.left.add, M.first.zero_of_fixed C₀ _ (h.inert₀ a ha),
    M.second.zero_of_fixed C₁ _ (h.inert₁ a ha)]
  exact congrArg (· + 0) (powers n)

theorem fixed_of_match (h : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → M.MatchAt v) :
    M.fixed := fun v hv h₀ h₁ => M.match_at (h v hv h₀ h₁)

end MarkedRoots
end Selmer.KummerAction

#print axioms Selmer.KummerAction.MarkedRoot.primitive
#print axioms Selmer.KummerAction.MarkedRoots.fixed_of_match

