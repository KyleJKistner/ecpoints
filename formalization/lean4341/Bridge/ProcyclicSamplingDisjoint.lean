import Bridge.ProcyclicSamplingRadical

/-!
# Exact independence of the radical vector and the attained residual image

The disjointness criterion is necessary and sufficient for product support.
It follows from p′ order on the determinant-one subgroup alone. For
irreducible p ≥ 5 the complementary case follows from perfectness.
The finite set of labels may include p itself.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
    (hp : 3 ≤ p.val)

local notation "L" => residual E p

abbrev LinearImage := (special E p n).range
abbrev Vector := Labels T (p.val ^ k)
abbrev Joint := (pair E p n k T hk).range
abbrev both := (special E p n).rangeRestrict.prod (labels p n k hk T)

theorem vector_power (v : Vector p k T) : v ^ (p.val ^ k) = 1 := by
  funext i
  exact Subtype.ext (v i).property

theorem prime_to_p_lift (hd : ¬ p.val ∣ Nat.card (Delta E p)) (g : BaseGal p n) :
    ∃ h : BaseGal p n, special E p n h = special E p n g ∧ labels p n k hk T h = 1 := by
  have he : g.val ∈ (level p n).ker := (toBase p n).symm g |>.property
  let x : Delta E p := ⟨(L).asGroupHom g.val,(delta_iff E p g.val).mpr
    (MonoidHom.mem_ker.mp (level_ker p n he))⟩
  have co : (p.val ^ k).Coprime (orderOf x) :=
    Nat.Coprime.of_dvd_right (orderOf_dvd_natCard x)
      ((p.property.coprime_iff_not_dvd.mpr hd).pow_left k)
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime co
  refine ⟨(g ^ (p.val ^ k)) ^ m,(special_iff E p n _ _).mpr ?_,?_⟩
  · have h := congrArg Units.val (congrArg Subtype.val hm)
    rw [Subgroup.coe_pow,Subgroup.coe_pow,map_pow,map_pow]
    exact h
  · rw [map_pow,map_pow,vector_power,one_pow]

include hp in
theorem common_iff_product :
    common E p n k T = cut (level p n) ↔ Function.Surjective (both E p n k hk T) := by
  rw [common_eq_iff E p n k T hk hp]
  constructor
  · intro h
    rintro ⟨⟨_,g,rfl⟩,v⟩
    have hv : v / labels p n k hk T g ∈ (special E p n).ker.map (labels p n k hk T) :=
      h.symm ▸ Subgroup.mem_top _
    obtain ⟨u,hu,e⟩ := hv
    refine ⟨u*g,Prod.ext (Subtype.ext ?_) ?_⟩
    · change special E p n (u*g) = special E p n g
      rw [map_mul,MonoidHom.mem_ker.mp hu,one_mul]
    · change labels p n k hk T (u*g) = v
      rw [map_mul,e,div_mul_cancel]
  · intro h
    apply top_unique
    intro v _
    obtain ⟨g,hg⟩ := h (1,v)
    exact ⟨g,MonoidHom.mem_ker.mpr (congrArg Subtype.val (congrArg Prod.fst hg)),
      congrArg Prod.snd hg⟩


include hp hk in
theorem common_of_delta (hd : ¬ p.val ∣ Nat.card (Delta E p)) :
    common E p n k T = cut (level p n) := by
  rw [common_eq_iff E p n k T hk hp]
  apply top_unique
  intro v _
  obtain ⟨g,hg⟩ := labels_onto p n k hk T hp v
  obtain ⟨h,he,hv⟩ := prime_to_p_lift E p n k hk T hd g
  refine ⟨g*h⁻¹,MonoidHom.mem_ker.mpr ?_,?_⟩
  · rw [map_mul,map_inv,he,mul_inv_cancel]
  · rw [map_mul,map_inv,hg,hv,inv_one,mul_one]

include hp hk in
theorem common_of_prime_to_p (hd : ¬ p.val ∣ Nat.card (L).asGroupHom.range) :
    common E p n k T = cut (level p n) :=
  common_of_delta E p n k hk T hp (fun h => hd
    (h.trans (Subgroup.card_dvd_of_le (show Delta E p ≤ (L).asGroupHom.range from inf_le_left))))

include hk in
theorem common_of_five (h₅ : 5 ≤ p.val) (hi : (L).IsIrreducible) :
    common E p n k T = cut (level p n) := by
  by_cases hd : p.val ∣ Nat.card (L).asGroupHom.range
  · exact common_eq_of_ge_five E p n k T hk h₅ (residual_full E p hi hd)
  · exact common_of_prime_to_p E p n k hk T (by omega) hd

def separate (x : Joint E p n k hk T) : LinearImage E p n × Vector p k T :=
  (⟨x.val.1,by obtain ⟨_,g,rfl⟩ := x; exact ⟨g,rfl⟩⟩,x.val.2)

theorem separate_read (g : BaseGal p n) :
    separate E p n k hk T ((pair E p n k T hk).rangeRestrict g) = both E p n k hk T g := rfl

theorem separate_injective : Function.Injective (separate E p n k hk T) := by
  intro a b h
  have h₁ := congrArg Subtype.val (congrArg Prod.fst h)
  have h₂ := congrArg Prod.snd h
  exact Subtype.ext (Prod.ext h₁ h₂)

include hp in
theorem separate_iff :
    Function.Bijective (separate E p n k hk T) ↔ common E p n k T = cut (level p n) := by
  rw [common_iff_product E p n k hk T hp]
  constructor
  · intro h y
    obtain ⟨⟨_,g,rfl⟩,e⟩ := h.2 y
    exact ⟨g,e⟩
  · intro h
    refine ⟨separate_injective E p n k hk T,fun y => ?_⟩
    obtain ⟨g,e⟩ := h y
    exact ⟨(pair E p n k T hk).rangeRestrict g,e⟩

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.prime_to_p_lift
#print axioms ECPoints.Curve.Sampling.common_iff_product
#print axioms ECPoints.Curve.Sampling.common_of_delta
#print axioms ECPoints.Curve.Sampling.common_of_prime_to_p
#print axioms ECPoints.Curve.Sampling.common_of_five
#print axioms ECPoints.Curve.Sampling.separate_iff
