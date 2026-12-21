import Selmer.WeilTowerLine

/-!
# Isotropy from distinct residual characters

If the square of the residual eigenvalue differs from the multiplier,
the pairing on a lifted stable cyclic summand vanishes over the mixed
ring. This only requires one element of the decomposition group.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.WeilTower
open ContinuousFibre

variable {k Y G : Type*} [Field k] [AddCommGroup Y] [Module k Y] [Group G]

def Separated (L₀ : G →* Module.End k Y) (χ₀ : G →* k) : Prop :=
  ∃ g, ∀ y : Y, y ≠ 0 → ∀ a : k, L₀ g y = a • y → a*a ≠ χ₀ g

variable {L₀ : G →* Module.End k Y} {χ₀ : G →* k}

/-- For example, one can take an inertia element with nontrivial
cyclotomic character acting trivially on the étale quotient. -/
theorem separated_of_polynomial (g : G) (neq : χ₀ g ≠ 1)
    (poly : ∀ y, L₀ g (L₀ g y) - (1 + χ₀ g) • (L₀ g y) + χ₀ g • y = 0) :
    Separated L₀ χ₀ := by
  refine ⟨g,fun y hy a ha => ?_⟩
  have he : ((a - 1) * (a - χ₀ g)) • y = 0 := by
    have h := poly y
    rw [ha,map_smul,ha,← mul_smul,← mul_smul,← sub_smul,← add_smul] at h
    rw [show (a - 1) * (a - χ₀ g) = a * a - (1 + χ₀ g) * a + χ₀ g by ring]
    exact h
  rcases mul_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hy) with h|h
  · rw [sub_eq_zero.mp h,mul_one]
    exact Ne.symm neq
  · rw [sub_eq_zero.mp h]
    intro e
    apply neq
    apply mul_left_cancel₀ (show χ₀ g ≠ 0 from (Group.isUnit g).map χ₀ |>.ne_zero)
    rw [e,mul_one]

variable {R B V W : Type*} [CommRing R] [CommRing B] [StarRing B] [StarRing k]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module B W]
  (i : V →+ W) (U : Submodule R V) (ι : R →+* B)
  (smul : ∀ a x, i (a • x) = ι a • i x)
  {p : W →+ Y} {L : G →* Module.End R V} {H : G →* Module.End B W}
  {f : Translation.Form B W} {f₀ : Translation.Form k Y} {χ : G →* B}
  (T : Chart.Transition p f χ f₀ χ₀ H L₀)
  (units : ∀ r, T.ρ r ≠ 0 → IsUnit r)
  (starred : ∀ a, T.ρ (star a) = T.ρ a)
  (gen : ∃ x ∈ U, p (i x) ≠ 0 ∧ ∀ y ∈ U, ∃ a : R, a • x = y)
  (sim : ∀ g x y, f.pair (H g x) (H g y) = χ g * f.pair x y)
  (act : ∀ g x, i (L g x) = H g (i x))
  (s : ∀ g x, x ∈ U → L g x ∈ U)

include smul units starred gen sim act s in
theorem diagonal (sep : Separated L₀ χ₀) :
    ∀ x ∈ U, f.pair (i x) (i x) = 0 := by
  obtain ⟨g,hg⟩ := sep
  obtain ⟨x,hx,nz,generate⟩ := gen
  obtain ⟨r,hr⟩ := generate _ (s g _ hx)
  have e : H g (i x) = ι r • i x := by rw [← act,← hr,smul]
  have u : IsUnit (ι r * star (ι r) - χ g) := by
    apply units
    rw [map_sub,map_mul,starred,T.char]
    exact sub_ne_zero.mpr (hg _ nz _ (by rw [← T.act,e,T.smul]))
  have zero : f.pair (i x) (i x) = 0 := by
    have h := sim g (i x) (i x)
    rw [e,f.smul,f.smul_right,← mul_assoc] at h
    exact u.mul_right_eq_zero.mp (by rw [sub_mul,h,sub_self])
  intro y hy
  obtain ⟨a,rfl⟩ := generate _ hy
  rw [smul,f.smul,f.smul_right,zero,mul_zero,mul_zero]

end Selmer.WeilTower

#print axioms Selmer.WeilTower.separated_of_polynomial
#print axioms Selmer.WeilTower.diagonal
