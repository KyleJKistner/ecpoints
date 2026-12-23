import MRField.Generator

/-!
# The active character gives a unit slope

Use the coordinate of a generator of the full character group.
The two geometric sums for the change of generator and its inverse
multiply to one in the ring of integers.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace QACorner
open MRField MRField.Orbit Finset
variable {p a : ℕ} [hp : Fact p.Prime]
local notation "ζ" => Coeff.z p a
local notation "π" => Coeff.pi p a
local notation "N" => p^(a+1)

theorem rotation_unit {x : Indices p a} (hx : orderOf x = p^(a+1))
    {j : ℕ} (ej : generator (p^(a+1)) ^ j = x) :
    ∃ d : (Coeff.O p a)ˣ, ζ^j - 1 = π * (d : Coeff.O p a) := by
  have all : Subgroup.zpowers x = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers,hx]
    exact (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _).symm
  obtain ⟨k,hk⟩ : ∃ k : ℕ, x^k = generator N := by
    apply (Submonoid.mem_powers_iff _ _).mp
    rw [mem_powers_iff_mem_zpowers,all]
    exact Subgroup.mem_top _
  have hz : orderOf ζ = N := (Coeff.primitive p a).toInteger_isPrimitiveRoot.eq_orderOf.symm
  have hf : IsOfFinOrder ζ := orderOf_pos_iff.mp (hz.symm ▸ (pow_pos hp.out.pos _ : 0 < N))
  have step : (ζ^j)^k = ζ := by
    rw [← pow_mul]
    conv_rhs => rw [← pow_one ζ]
    rw [hf.pow_eq_pow_iff_modEq,hz,← generator_order N,
      ← (isOfFinOrder_of_finite _).pow_eq_pow_iff_modEq,pow_mul,ej,hk,pow_one]
  let u := ∑ r ∈ range j, ζ^r
  let v := ∑ r ∈ range k, (ζ^j)^r
  have e : π * u = ζ^j-1 := mul_geom_sum _ _
  have nz : π ≠ 0 := sub_ne_zero.mpr
    ((Coeff.primitive p a).toInteger_isPrimitiveRoot.ne_one
      (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)))
  have eq : u*v = 1 := by
    apply mul_left_cancel₀ nz
    rw [← mul_assoc,e,mul_one]
    unfold v
    rw [mul_geom_sum,step]
    rfl
  exact ⟨⟨u,v,eq,(mul_comm _ _).trans eq⟩,e.symm⟩

end QACorner
#print axioms QACorner.rotation_unit
