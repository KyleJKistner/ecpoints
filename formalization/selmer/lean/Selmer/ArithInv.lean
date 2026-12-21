import Selmer.ArithInvIso

/-!
# Mixed input over a finite coefficient ring from scalar Bockstein control

The input here includes neither an integral invariant nor a chosen local
cochain. Residual cohomology, scalar localization injectivity and local
Kummer lifting of H¹ classes produce the integral invariants with the
product formula, reduction on every local H² and the trace normalization.
For a prime-power modulus, use ArithInv.Step.primePower.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv

variable {B k : Type*} [CommRing B] [StarRing B] [Finite B] [Field k]
  {n : ℕ} {φ : ZMod n →+* B} {ρ : B →+* k} {t : ZMod n}

/-- Surjectivity from a cyclic coefficient ring also settles the
involution on the residue quotient. -/
theorem Step.residue_star (D : Step (ρ.comp φ) t) (hn : 0 < n)
    (units : ∀ r, ρ r ≠ 0 → IsUnit r) (x : B) : ρ (star x) = ρ x := by
  obtain ⟨z,hz⟩ := D.onto (ρ x)
  have repr : ∃ m : ℕ, (m : ZMod n) = z := by
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n =>
      change Fin (n+1) at z
      exact ⟨z.val,Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt z.isLt))⟩
  obtain ⟨m,rfl⟩ := repr
  rw [RingHom.comp_apply,map_natCast] at hz
  have e : x - (m : B) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr (by rw [map_sub,hz,sub_self])
  have he := Ideal.pow_mem_pow e (Nat.card B)
  rw [ProjectiveTables.JetRing.ker_nilpotent units,Ideal.mem_bot] at he
  have h : ρ (star (x - (m : B))) = 0 := by
    apply pow_eq_zero (n := Nat.card B)
    rw [← map_pow,← star_pow,he,star_zero,map_zero]
  rwa [star_sub,star_natCast,map_sub,hz,sub_eq_zero] at h

end Selmer.ArithInv

namespace Selmer.MixedTrace.Data.Input
open ArithDual ArithInv ContinuousFibre ResidualRows Boundary Subcomplex

universe u
variable {B V Γ S : Type*} {k W : Type u}
  [CommRing B] [StarRing B] [Finite B] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [AddCommGroup V] [Module B V] [AddCommGroup W] [Module k W] [Finite W]
  [Group Γ] [Fintype S] {A : Sites Γ S}
  {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End B V} {L₀ : Γ →* Module.End k W}
  {F : Diagram A L N O} {G : Diagram A L₀ N O}
  {f : Translation.Form B V} {f₀ : Translation.Form k W}
  {χ : Γ →* B} {χ₀ : Γ →* k} {p : V →+ W}
  {n : ℕ} {ω : Γ →* ZMod n}
  (hn : 0 < n) (φ : ZMod n →+* B)
  (red : Chart.Transition p f χ f₀ χ₀ L L₀)
  (charts : Chart.Family p (RingHom.ker red.ρ) f χ f₀ χ₀ F G)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

set_option maxHeartbeats 900000 in
theorem of_bockstein
    (character : ∀ g, φ (ω g) = χ g)
    (units : ∀ r, red.ρ r ≠ 0 → IsUnit r) (odd : (2 : k) ≠ 0)
    (kernel : ∀ x, p x = 0 → x ∈ RingHom.ker red.ρ • (⊤ : Submodule B V))
    (fixed : ∀ w, (∀ g, L₀ g w = w) → w = 0)
    {H : ScalarRealization.Conditions χ₀ N}
    {K : ∀ v, ScalarRealization.Conditions (χ₀.comp (A.loc v)) (O v)}
    {I : ∀ v, (K v).H2 →ₗ[k] k}
    (D : Cohomology G (residual_sim red sim) H K I)
    {t : ZMod n} (step : Step (red.ρ.comp φ) t)
    (C : Control (A := A) (red.ρ.comp φ) ω H K)
    (v : S) (onto : Function.Surjective (I v)) :
    ∃ (T : Data A ω N O) (M : T.Input hn φ red charts),
      M.model.Normalized (ScalarRealization.Data.ofLocal A H K G.loc I D.reciprocal) ∧
      Matches (K := K) T C.char I ∧
      ∀ w, Function.Surjective (I w) → Function.Bijective (classInv T w) := by
  obtain ⟨T,z,hz,compat⟩ := C.construct_matching step I D.reciprocal D.exactness hn v
    (scalar_CD (K v) (D.loccd v)) onto
  have hz' : red.ρ (φ (T.inv v z)) = 1 := by rw [hz,map_one,map_one]
  have M := of_cohomology T hn φ red charts sim character units odd kernel
    (step.residue_star hn units) fixed D v z (hz'.trans_ne one_ne_zero)
  refine ⟨T,M,?_,compat,?_⟩
  · apply M.normalized_ofLocal H K I D.reciprocal D.exactness v z hz'
    exact (compat v z).symm.trans hz'
  · exact fun w onto' => compat.bijective hn step w (scalar_CD (K w) (D.loccd w))
      ⟨D.invariant w,onto'⟩

end Selmer.MixedTrace.Data.Input

#print axioms Selmer.ArithInv.Step.residue_star
#print axioms Selmer.MixedTrace.Data.Input.of_bockstein
