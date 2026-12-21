import Bridge.ThreeCriterion

/-!
# An actual one-position obstruction

The curve y²+y=x³−x has discriminant 37 and full mod-three image.
The proof of the second assertion uses the quartic modulo two.
All label sets containing 37 give the exact finite-group discrepancy.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix IntermediateField Selmer
open scoped MatrixGroups Matrix
open ECPoints.SilentThree
namespace ECPoints.Curve.Record.Kummer.Resolvent.Example37
set_option synthInstance.maxSize 4096
open scoped Classical


def E : WeierstrassCurve ℚ := ⟨0,0,1,-1,0⟩
abbrev q : Nat.Primes := ⟨37,by decide⟩

theorem delta : E.Δ = 37 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]

instance : E.IsElliptic := ⟨by rw [delta]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

theorem psi_eq (x : ℚ) : psi E x = 3*x^4 - 6*x^2 + 3*x - 1 := by
  unfold psi E WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
    WeierstrassCurve.b₈
  ring

theorem no_root (x : ℚ) : psi E x ≠ 0 := by
  intro h
  have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  rw [psi_eq, ← Rat.num_div_den x] at h
  have hi : 3*x.num^4 - 6*x.num^2*(x.den : ℤ)^2 + 3*x.num*(x.den : ℤ)^3 -
      (x.den : ℤ)^4 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    field_simp at h
    linear_combination h
  have hm := congrArg (Int.cast : ℤ → ZMod 2) hi
  push_cast at hm
  have hp : ∀ a b : ZMod 2, 3*a^4 - 6*a^2*b^2 + 3*a*b^3 - b^4 = 0 →
      a = 0 ∧ b = 0 := by decide +kernel
  obtain ⟨hn,hd'⟩ := hp _ _ hm
  have hn' : 2 ∣ x.num.natAbs := Int.natAbs_dvd_natAbs.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd x.num 2).mp hn)
  have h2 := Nat.dvd_gcd hn' ((ZMod.natCast_eq_zero_iff _ _).mp hd')
  rw [Nat.coprime_iff_gcd_eq_one.mp x.reduced] at h2
  exact (by decide : ¬ 2 ∣ 1) h2

theorem noncube : ¬ ∃ t : ℚ, E.Δ = t^3 := by
  rintro ⟨t,ht⟩
  have he : (37 : ℕ) = t.num.natAbs^3 := by
    have h' : ((37 : ℕ) : ℚ) = t^3 := by norm_num [← ht,delta]
    exact (by simpa only [Rat.num_natCast,Int.natAbs_natCast,Rat.num_pow,Int.natAbs_pow]
      using congrArg (fun z : ℚ => z.num.natAbs) h')
  have hf := congrArg (fun n : ℕ => n.factorization 37) he
  beta_reduce at hf
  rw [(show Nat.Prime 37 by decide).factorization_self, Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] at hf
  omega

theorem onto : Function.Surjective (residual E three).asGroupHom :=
  full E no_root noncube


variable (B : Finset Nat.Primes) (hB : q ∈ B)

include hB in
theorem support : Supported E B (fun i => (37 : ℕ).factorization i.val.val) := by
  apply integral_supported E B 37 1 (by norm_num [delta])
  intro r hr
  have hr' : r = q := Subtype.ext (((Nat.dvd_prime (by decide : Nat.Prime 37)).mp hr).resolve_left
    r.property.ne_one)
  exact hr' ▸ hB

include hB in
theorem exact_common (n k : ℕ) (hk : k+1 ≤ n+1) :
    common E three n (k+1) B = withRoot (cut (level three n)) (w E) ∧
    relativeFinrank (common_le E three n (k+1) B) = 3 ∧ w E ^ 3 = 37 :=
  ⟨common_exact E n k B _ onto (support B hB) hk,
    degree_three E n k B _ onto (support B hB) hk,
    by rw [w_pow,delta]; norm_num⟩

include hB in
theorem exact_tv (n k : ℕ) (hk : k+1 ≤ n+1)
    [Fintype (rootsOfUnity (3 ^ (k+1)) QB)] (l : ℕ) (e : Equiv.Perm (A3 (k+1) B)) :
    tv (repeated (primeLaw E n (k+1) B hk) l ∘ e) (flat (A3 (k+1) B)) =
      2 / (3 * 5^(l+1)) :=
  discriminant_discrepancy E n k B _ onto (support B hB) hk l e

include hB in
theorem one_step [Fintype (rootsOfUnity 3 QB)] :
    tv (primeLaw E 0 1 B le_rfl) (flat (A3 1 B)) = 2 / 15 := by
  let _ : Fintype (rootsOfUnity (3 ^ (0+1)) QB) := inferInstanceAs
    (Fintype (rootsOfUnity 3 QB))
  have he := exact_tv B hB 0 0 le_rfl 0 (Equiv.refl _)
  change tv (primeLaw E 0 1 B le_rfl) (flat (A3 1 B)) = _ at he
  rw [he]
  norm_num

#print axioms delta
#print axioms no_root
#print axioms noncube
#print axioms onto
#print axioms exact_common
#print axioms exact_tv
#print axioms one_step

end ECPoints.Curve.Record.Kummer.Resolvent.Example37
