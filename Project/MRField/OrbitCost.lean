import MRField.InitialDepth

/-! # Paying for a fixed scalar factor at the first vertex -/
noncomputable section
set_option autoImplicit false
namespace MRField.Initial
open MRChecks.Power Submodule
variable {R M G : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {π : R} (ρ : G → Module.End R M) {e : ℕ}

/-- One extra digit of primitive depth costs at most one extra digit in the orbit. -/
theorem orbit_cost (h : ∀ x ∉ multiples π 2 M,
    multiples π e M ≤ span R (Set.range fun g => ρ g x))
    (b : ℕ) : ∀ x ∉ multiples π (b+2) M,
    multiples π (e+b) M ≤ span R (Set.range fun g => ρ g x) := by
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
      let U := span R (Set.range fun g => ρ g (π • y))
      have le : span R (Set.range fun g => ρ g y) ≤ U.comap (π • LinearMap.id) := by
        apply span_le.mpr
        rintro _ ⟨g,rfl⟩
        change π • ρ g y ∈ U
        exact subset_span ⟨g,map_smul (ρ g) π y⟩
      rintro _ ⟨z,rfl⟩
      rw [← Nat.add_assoc,pow_succ' π,mul_smul]
      exact le (ih y small ⟨z,rfl⟩)
    exact (weaken π (Nat.le_add_right e _)).trans
      (h x fun hx => hi (weaken π (show 1 ≤ 2 by decide) hx))

theorem orbit_bound (h : ∀ x ∉ multiples π 2 M,
    multiples π e M ≤ span R (Set.range fun g => ρ g x))
    {b n : ℕ} (enough : e + b ≤ n) : ∀ x ∉ multiples π (b+2) M,
    multiples π n M ≤ span R (Set.range fun g => ρ g x) :=
  fun x hx => (weaken π enough).trans (orbit_cost ρ h b x hx)

end MRField.Initial
#print axioms MRField.Initial.orbit_bound
