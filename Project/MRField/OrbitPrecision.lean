import MRField.OrbitCost

/-! # Orbit estimates need only be proved modulo the next digit

The test applies first to a span augmented by the recorded precision,
so the coefficient ring here can be the global ring of integers.
-/
noncomputable section
set_option autoImplicit false
namespace MRField.Initial
open MRChecks.Power MRChecks.Scored Submodule
variable {R M G : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {π : R} {e l : ℕ} {ρ : G → Module.End R M}

def enough (π : R) (e u : ℕ) (ρ : G → Module.End R M) :=
  ∀ x ∉ multiples π u M, multiples π e M ≤
    span R (Set.range fun g => ρ g x) ⊔ multiples π (e+1) M

theorem finer {P : Submodule R M}
    (h : multiples π e M ≤ P ⊔ multiples π (e+1) M) (n : ℕ) :
    multiples π e M ≤ P ⊔ multiples π n M := by
  induction n with
  | zero =>
    exact le_sup_of_le_right (weaken π (Nat.zero_le _))
  | succ n ih =>
    by_cases hn : n < e
    · exact le_sup_of_le_right (weaken π hn)
    refine ih.trans (sup_le le_sup_left ?_)
    rintro _ ⟨z,rfl⟩
    obtain ⟨a,ha,b,⟨y,rfl⟩,eq⟩ := Submodule.mem_sup.mp (h (show π^e • z ∈ multiples π e M from ⟨z,rfl⟩))
    have he : π^n • z = π^(n-e) • (π^e • z) := by
      rw [← mul_smul,← pow_add,Nat.sub_add_cancel (le_of_not_gt hn)]
    rw [he,← eq,smul_add]
    apply Submodule.mem_sup.mpr
    refine ⟨_,P.smul_mem _ ha,_,⟨y,?_⟩,rfl⟩
    rw [← mul_smul,← pow_add,show n-e+(e+1) = n+1 by omega]

theorem enough.more {u : ℕ} (h : enough π e u ρ) (le : e ≤ l) :
    enough π l u ρ :=
  fun x hx => (weaken π le).trans (finer (h x hx) _)

theorem enough.scale (h : enough π e 2 ρ) (b : ℕ) :
    enough π (e+b) (b+2) ρ := by
  induction b with
  | zero => exact h
  | succ b ih =>
    intro x hx
    by_cases hi : x ∈ multiples π 1 M
    · obtain ⟨y,hy⟩ := hi
      rw [pow_one] at hy
      subst x
      have small : y ∉ multiples π (b+2) M := by
        rintro ⟨z,rfl⟩
        apply hx
        exact ⟨z,by rw [show b+1+2 = b+2+1 by omega,pow_succ' π (b+2),mul_smul]⟩
      let U := span R (Set.range fun g => ρ g (π • y)) ⊔ multiples π (e+(b+1)+1) M
      have le : span R (Set.range fun g => ρ g y) ⊔ multiples π (e+b+1) M ≤
          U.comap (π • LinearMap.id) := by
        refine sup_le (span_le.mpr ?_) ?_
        · rintro _ ⟨g,rfl⟩
          change π • ρ g y ∈ U
          exact (le_sup_left : span R (Set.range fun g => ρ g (π • y)) ≤ U)
            (subset_span ⟨g,map_smul (ρ g) π y⟩)
        rintro _ ⟨z,rfl⟩
        change π • π^(e+b+1) • z ∈ U
        apply (le_sup_right : multiples π (e+(b+1)+1) M ≤ U)
        exact ⟨z,by rw [← Nat.add_assoc e b 1,pow_succ' π (e+b+1),mul_smul]⟩
      rintro _ ⟨z,rfl⟩
      rw [← Nat.add_assoc,pow_succ' π,mul_smul]
      exact le (ih y small ⟨z,rfl⟩)
    exact h.more (Nat.le_add_right e (b+1)) x fun hx =>
      hi (weaken π (show 1 ≤ 2 by decide) hx)

end MRField.Initial
#print axioms MRField.Initial.enough.scale
#print axioms MRField.Initial.finer
