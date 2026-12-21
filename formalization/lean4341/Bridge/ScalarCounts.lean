import Bridge.BarDimension
import Bridge.PermutationUpgrade
import OAI.NumberTheory.Transcendence.Modularity.Def.LocalDuality

/-!
# Finiteness from scalar counts on open subgroups

Only open subgroups on which the specified prime-field character is
trivial appear. The arithmetic application is its cyclotomic character,
so the auxiliary number fields all contain the p-th roots of unity.

Uses the exactness and Shapiro APIs of openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2. The finiteness argument is
adapted from Modularity.Def.LocalUpper (Apache License 2.0) to a global
hypothesis on the trivial coefficient only.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open Function Representation Module Filter
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
local notation "k" => ZMod p
local infix:25 " ⟶ " => IntertwiningMap
variable {w : G →* (ZMod p)ˣ}

abbrev scalar (p : Nat.Primes) (G : Type) [Group G] := trivial (ZMod p) G (ZMod p)

/-- The single arithmetic input. D(0) is h⁰ − h¹ + h². -/
structure ScalarCounts (p : Nat.Primes) {G : Type} [Group G] [TopologicalSpace G]
    (w : G →* (ZMod p)ˣ) : Prop where
  lc : IsLocallyConstant w
  test : ∀ (U : Subgroup G), IsOpen (U : Set G) → U ≤ w.ker →
    Both (scalar p U) ∧ 2 * D 0 (scalar p U) + (U.index : ℤ) = 0

namespace ScalarCounts

/-- An input with only cardinalities. The same class-group contribution
is allowed in both exponents and cancels. -/
theorem of_sizes (lc : IsLocallyConstant w)
    (h : ∀ (U : Subgroup G), IsOpen (U : Set G) → U ≤ w.ker →
      ∃ a r : ℕ, U.index = 2*r ∧
        Nat.card (Z (scalar p U)) = p.val^(a+r+1) ∧
        Nat.card (H (scalar p U)) = p.val^a) : ScalarCounts p w := by
  refine ⟨lc,?_⟩
  intro U ho hw
  obtain ⟨a,r,hi,hz,hh⟩ := h U ho hw
  have : Finite (Z (scalar p U)) := Nat.finite_of_card_ne_zero
    (hz.symm ▸ pow_ne_zero _ p.property.ne_zero)
  have : Finite (H (scalar p U)) := Nat.finite_of_card_ne_zero
    (hh.symm ▸ pow_ne_zero _ p.property.ne_zero)
  refine ⟨⟨inferInstance,inferInstance⟩,?_⟩
  rw [Module.natCard_eq_pow_finrank (K := k),Nat.card_zmod] at hz hh
  rw [D,hi,Module.finrank_self,Nat.pow_right_injective p.property.two_le hz,
    Nat.pow_right_injective p.property.two_le hh]
  push_cast
  omega

variable [IsTopologicalGroup G] {M : Type} [AddCommGroup M] [Module (ZMod p) M]
  [Finite M] {μ : Representation (ZMod p) G M}

/-- Trivial-action coefficients of any finite dimension. -/
theorem trivial_both (h : Both (scalar p G)) (lc : IsLocallyConstant μ)
    (fix : ∀ g, μ g = 1) : Both μ := by
  induction n : finrank k M using Nat.strong_induction_on generalizing M with
  | h n ih =>
    cases subsingleton_or_nontrivial M
    · exact both_zero.1
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero k hx
    let π : μ ⟶ scalar p G := ⟨f,fun g => by rw [fix]; rfl⟩
    have s := ker_seq lc (show Surjective π from LinearMap.surjective_of_ne_zero
      (show f ≠ 0 from fun e => hf (by rw [e]; rfl)))
    have e := s.dim
    rw [n,Module.finrank_self] at e
    exact s.finite (ih _ (by omega) s.left
       (fun g => MonoidHom.mem_ker.mp (ker_inj s.inj (MonoidHom.mem_ker.mpr (fix g)))) rfl) h

variable [CompactSpace G] (C : ScalarCounts p w)

include C

theorem finite_cover (lc : IsLocallyConstant μ) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ Both (permute μ (G ⧸ U)) := by
  let U := μ.ker ⊓ w.ker
  have ho : IsOpen (U : Set G) := (op_ker lc).inter (C.lc {1})
  have := U.quotient_finite_of_isOpen ho
  exact ⟨U,ho,(coset U ho).both lc (trivial_both (C.test U ho inf_le_right).1
    (lc.comp_continuous continuous_subtype_val) (fun g => g.2.1))⟩

theorem finiteZ (lc : IsLocallyConstant μ) : Finite (Z μ) := by
  obtain ⟨U,ho,h,_⟩ := C.finite_cover lc
  exact Finite.of_injective _ (inj_zm (μ := permute μ (G ⧸ U)) (coset U ho).inj_diag)

theorem both (lc : IsLocallyConstant μ) : Both μ := by
  obtain ⟨U,ho,_,h⟩ := C.finite_cover lc
  have := U.quotient_finite_of_isOpen ho
  let o := coset U ho
  have s := cok_seq (o.lc_permute lc) o.inj_diag
  have := Finite.of_surjective _ s.surj
  have := C.finiteZ s.right
  exact ⟨C.finiteZ lc,finite_mid s.exact_δh⟩

end ScalarCounts
end ECPoints.Global

#print axioms ECPoints.Global.ScalarCounts.of_sizes
#print axioms ECPoints.Global.ScalarCounts.both
