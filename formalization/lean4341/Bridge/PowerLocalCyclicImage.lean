import Bridge.PrimeSubfield
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A cyclic factor and a bounded abelian p-group

Modulo the lift of a generator, the product subgroup has exponent
dividing p^n. If the quotient were nontrivial, an index-p quotient
would give a nontrivial character killing that lift. The divisibility
of the generator order then forces the second projection to be injective.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace ECPoints.PowerLocal.CyclicImage
open scoped Classical

variable (p : Nat.Primes)
local notation "C" => Multiplicative (ZMod p.val)

/-- The normalized character on a cyclic group with a specified generator. -/
def character {U : Type*} [Group U] (u : U) (gen : ∀ a, a ∈ Subgroup.zpowers u)
    (div : p.val ∣ orderOf u) : U →* (C) :=
  (AddMonoidHom.toMultiplicative (ZMod.castHom div (ZMod p.val)).toAddMonoidHom).comp
    (zmodMulEquivOfGenerator gen (orderOf_eq_card_of_forall_mem_zpowers gen).symm).symm.toMonoidHom

theorem character_apply {U : Type*} [Group U] (u : U) (gen : ∀ a, a ∈ Subgroup.zpowers u)
    (div : p.val ∣ orderOf u) : character p u gen div u = Multiplicative.ofAdd 1 := by
  rw [character,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
    zmodMulEquivOfGenerator_symm_apply_generator]
  exact congrArg Multiplicative.ofAdd (map_one (ZMod.castHom div (ZMod p.val)))

theorem exists_character {U : Type*} [Group U] (u : U) (gen : ∀ a, a ∈ Subgroup.zpowers u)
    (div : p.val ∣ orderOf u) : ∃ χ : U →* (C), χ u = Multiplicative.ofAdd 1 :=
  ⟨character p u gen div,character_apply p u gen div⟩

theorem pgroup_trivial {Q : Type} [CommGroup Q] [Finite Q] (hp : IsPGroup p.val Q)
    (tests : ∀ χ : Q →* (C), χ = 1) (x : Q) : x = 1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  by_contra hx
  have proper : (⊥ : Subgroup Q) ≠ ⊤ :=
    fun h => hx (Subgroup.mem_bot.mp (h.ge (Subgroup.mem_top x)))
  obtain ⟨N,_,hn,_⟩ := PrimeSubfield.maximal hp proper
  have card : Nat.card (C) = p.val := by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
  let e : Q ⧸ N ≃* (C) := mulEquivOfPrimeCardEq hn card
  have h : N = ⊤ := by
    apply top_unique
    intro y _
    apply (QuotientGroup.eq_one_iff y).mp
    apply e.map_eq_one_iff.mp
    exact DFunLike.congr_fun (tests (e.toMonoidHom.comp (QuotientGroup.mk' N))) y
  exact p.property.ne_one (hn.symm.trans (Subgroup.index_eq_one.mpr h))

variable (n : ℕ) {G U : Type} [CommGroup G] [CommGroup U] [Finite G] [Finite U]
  (exp : ∀ a : G, a ^ (p.val^n) = 1)
  (u : U) (gen : ∀ a, a ∈ Subgroup.zpowers u) (div : p.val^n ∣ orderOf u)
  (H : Subgroup (G × U)) (t : H) (ht : t.val.2 = u)
  (tests : ∀ χ : H →* Multiplicative (ZMod p.val), χ t = 1 → χ = 1)

omit [Finite G] in
include exp gen ht in
theorem quotient_exponent (y : H ⧸ Subgroup.zpowers t) : y ^ (p.val^n) = 1 := by
  let π := QuotientGroup.mk' (Subgroup.zpowers t)
  have hz : π t = 1 := (QuotientGroup.eq_one_iff t).mpr (Subgroup.mem_zpowers t)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers t) y
  obtain ⟨a,ha⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite u).mem_powers_iff_mem_zpowers.mpr (gen x.val.2))
  have snd : (x / t^a).val.2 = 1 := by
    change x.val.2 / t.val.2 ^ a = 1
    rw [ht,div_eq_one]
    exact ha.symm
  have kill : (x / t^a) ^ (p.val^n) = 1 := by
    refine Subtype.ext (Prod.ext (exp (x / t^a).val.1) ?_)
    change (x / t^a).val.2 ^ (p.val^n) = 1
    rw [snd,one_pow]
  have e := congrArg π kill
  rw [map_pow,map_div,map_pow,hz,one_pow,div_one,map_one] at e
  exact e

include exp gen ht tests in
theorem generated (x : H) : x ∈ Subgroup.zpowers t := by
  let π := QuotientGroup.mk' (Subgroup.zpowers t)
  have hz : π t = 1 := (QuotientGroup.eq_one_iff t).mpr (Subgroup.mem_zpowers t)
  have hp : IsPGroup p.val (H ⧸ Subgroup.zpowers t) :=
    fun y => ⟨n,quotient_exponent p n exp u gen H t ht y⟩
  apply (QuotientGroup.eq_one_iff x).mp
  apply pgroup_trivial p hp
  intro χ
  have eq := tests (χ.comp π) (by rw [MonoidHom.comp_apply,hz,map_one])
  apply MonoidHom.ext
  intro y
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers t) y
  exact DFunLike.congr_fun eq z

include exp gen div ht tests in
theorem kernel (x : H) (hx : x.val.2 = 1) : x.val.1 = 1 := by
  obtain ⟨a,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite t).mem_powers_iff_mem_zpowers.mpr (generated p n exp u gen H t ht tests x))
  change t.val.2 ^ a = 1 at hx
  rw [ht] at hx
  obtain ⟨b,hb⟩ := div.trans (orderOf_dvd_iff_pow_eq_one.mpr hx)
  change t.val.1 ^ a = 1
  rw [hb,pow_mul,exp,one_pow]

end ECPoints.PowerLocal.CyclicImage

#print axioms ECPoints.PowerLocal.CyclicImage.character_apply
#print axioms ECPoints.PowerLocal.CyclicImage.exists_character
#print axioms ECPoints.PowerLocal.CyclicImage.quotient_exponent
#print axioms ECPoints.PowerLocal.CyclicImage.generated
#print axioms ECPoints.PowerLocal.CyclicImage.kernel
