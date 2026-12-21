import Bridge.CurveInertia

/-!
# Adjoining a rational radical to a test field

The degree divides m as soon as the old field contains μ_m. No
irreducibility of the binomial is needed. The field remains Galois
over ℚ if the old field was, and no new primes away from the
exponent and radicand can ramify.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef
open NumberField IntermediateField Module
open ECPoints ECPoints.Curve ECPoints.Curve.Record


namespace ECPoints.Curve.Record
section General

variable (M : IntermediateField ℚ QB) (x : QB)

abbrev withRoot := M ⊔ ℚ⟮x⟯
theorem root_le : M ≤ withRoot M x := le_sup_left

theorem root_finite [FiniteDimensional ℚ M] : FiniteDimensional ℚ (withRoot M x) := by
  let _ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  exact IntermediateField.finiteDimensional_sup _ _

theorem fixing_root (g : GQ) : g ∈ (withRoot M x).fixingSubgroup ↔
    g ∈ M.fixingSubgroup ∧ g x = x := by
  rw [withRoot,IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf,
    IntermediateField.mem_fixingSubgroup_iff ℚ⟮x⟯]
  apply and_congr_right
  intro _
  refine ⟨fun h => h x (mem_adjoin_simple_self _ _),fun h y hy => ?_⟩
  apply IntermediateField.adjoin_induction ℚ (p := fun z _ => g z = z) _ _ _ _ _ hy
  · rintro a (rfl : a = x)
    exact h
  · exact g.commutes
  · intro a b _ _ ha hb
    rw [map_add,ha,hb]
  · intro a _ ha
    rw [map_inv₀,ha]
  · intro a b _ _ ha hb
    rw [map_mul,ha,hb]

variable {m r : ℕ} (hm : ∀ y : QB, y ^ m = 1 → y ∈ M) (hx : x ^ m = (r : QB))
  (hn : x ≠ 0)

include hx hn in
theorem ratio_pow (g : GQ) : (g x / x) ^ m = 1 := by
  rw [div_pow, ← map_pow, hx,map_natCast]
  exact div_self (hx ▸ pow_ne_zero m hn)

/-- The Kummer homomorphism on the subgroup fixing M. -/
def rootChar [NeZero m] (hm : ∀ y : QB, y ^ m = 1 → y ∈ M) (hx : x ^ m = (r : QB))
    (hn : x ≠ 0) : M.fixingSubgroup →* rootsOfUnity m QB where
  toFun g := rootsOfUnity.mkOfPowEq (g.val x / x) (ratio_pow x hx hn g.val)
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact div_self hn
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change g.val (h.val x) / x = g.val x / x * (h.val x / x)
    have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.property _
      (hm _ (ratio_pow x hx hn h.val))
    rw [map_div₀] at he
    rw [← he]
    have hg : g.val x ≠ 0 := fun h => hn (g.val.injective
      (h.trans (map_zero g.val).symm))
    field_simp

include hm hx hn in
theorem root_degree_dvd [FiniteDimensional ℚ M] [NeZero m] :
    relativeFinrank (root_le M x) ∣ m := by
  let f := rootChar M x hm hx hn
  have he : f.ker = (withRoot M x).fixingSubgroup.subgroupOf M.fixingSubgroup := by
    ext g
    rw [MonoidHom.mem_ker,Subgroup.mem_subgroupOf,fixing_root,and_iff_right g.property]
    constructor
    · intro h
      exact (div_eq_one_iff_eq hn).mp (congrArg Units.val (congrArg Subtype.val h))
    · intro h
      exact Subtype.ext (Units.ext ((div_eq_one_iff_eq hn).mpr h))
  rw [relative_index, Subgroup.relIndex,← he,Subgroup.index_ker]
  have h := f.range.card_subgroup_dvd_card
  rw [(primitive_zeta (NeZero.ne m)).card_rootsOfUnity] at h
  exact h


include hm hx hn in
theorem root_galois [IsGalois ℚ M] : IsGalois ℚ (withRoot M x) := by
  have hN := (InfiniteGalois.normal_iff_isGalois M).mpr inferInstance
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  constructor
  intro g hg h
  obtain ⟨hg',hfix⟩ := (fixing_root M x g).mp hg
  refine (fixing_root M x _).mpr ⟨hN.conj_mem g hg' h,?_⟩
  have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg' _
    (hm _ (ratio_pow x hx hn h⁻¹))
  rw [map_div₀,hfix] at he
  have hh := (div_left_inj' hn).mp he
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hh,← AlgEquiv.mul_apply,mul_inv_cancel]
  rfl

include hx in
/-- A rational radical is unramified at primes coprime to m and r. -/
theorem inertia_radical (q : Nat.Primes) (hmq : ¬ q.val ∣ m) (hrq : ¬ q.val ∣ r)
    {g : GLoc q} (hg : g ∈ inertia q) : loc q g x = x := by
  let a := via q x
  have he : a ^ m = (r : QL q) := by
    rw [show a = via q x from rfl, ← map_pow,hx,map_natCast]
  have he₀ : m ≠ 0 := fun h => hmq (h ▸ dvd_zero _)
  have ha : ‖a‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one he₀).mp (by
    rw [← norm_pow,he,norm_nat_unit q hrq,one_pow])
  have hn : a ≠ 0 := norm_pos_iff.mp (ha.symm ▸ zero_lt_one)
  apply (via q).injective
  rw [via_loc]
  apply (div_eq_one_iff_eq hn).mp
  apply root_small_one q _ hmq
  · rw [div_eq_mul_inv, small_mul q (by rw [norm_gloc,ha]) (by simp [ha]),small_inv,
      small_inertia q hg, mul_inv_cancel₀ ((small_ne_zero q).mpr ha)]
  · rw [div_pow,← map_pow,he,map_natCast]
    exact div_self (he ▸ pow_ne_zero _ hn)

include hx in
/-- Even when M is not normal over the rationals, each conjugate of x
satisfies the same binomial, so all rational inertia tests succeed. -/
theorem root_unram [NumberField M] [NumberField (withRoot M x)]
    (q : Nat.Primes) (hu : Unram M q) (hmq : ¬ q.val ∣ m) (hrq : ¬ q.val ∣ r) :
    Unram (withRoot M x) q := by
  apply (unram_iff_fix_conj _ q).mpr
  intro g hg h
  refine (fixing_root M x _).mpr ⟨(unram_iff_fix_conj _ q).mp hu g hg h,?_⟩
  have hh : h x ^ m = (r : QB) := by rw [← map_pow,hx,map_natCast]
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,inertia_radical _ hh _ hmq hrq hg,
    ← AlgEquiv.mul_apply, inv_mul_cancel]
  rfl

end General

section Relative

variable {K M : IntermediateField ℚ QB} (x : QB) {m r : ℕ}

/-- Read the relative Galois assertion using the literal inclusion. -/
def relativeGalois (h : K ≤ M) : Prop :=
  let _ := (inclusion h).toAlgebra
  IsGalois K M

theorem relativeGalois_iff (h : K ≤ M) :
    relativeGalois h ↔ IsGalois K (extendScalars h) := by rfl

theorem relativeGalois_of_absolute (h : K ≤ M) [IsGalois ℚ M] : relativeGalois h := by
  let _ := (inclusion h).toAlgebra
  let _ : IsScalarTower ℚ K M :=
    IsScalarTower.of_algebraMap_eq (fun a => ((inclusion h).commutes a).symm)
  exact IsGalois.tower_top_of_isGalois ℚ K M

/-- For the paper it suffices that M be Galois over the cyclotomic base,
which is itself Galois over the rationals. -/
theorem root_relative_galois [IsGalois ℚ K] (h : K ≤ M) (hM : relativeGalois h)
    (hm : ∀ y : QB, y ^ m = 1 → y ∈ K) (hx : x ^ m = (r : QB))
    (hn : x ≠ 0) : relativeGalois (h.trans (root_le M x)) := by
  let _ := root_galois K x hm hx hn
  let _ := (relativeGalois_iff h).mp hM
  let _ := (relativeGalois_iff _).mp (relativeGalois_of_absolute (root_le K x))
  have hs : IsGalois K (extendScalars h ⊔ extendScalars (root_le K x) : IntermediateField K QB) :=
    inferInstance
  rw [extendScalars_sup,← relativeGalois_iff] at hs
  have he : M ⊔ withRoot K x = withRoot M x := by
    rw [withRoot,← sup_assoc,sup_of_le_left h]
  have move {U V : IntermediateField ℚ QB} (e : U = V) {hu : K ≤ U} {hv : K ≤ V}
      (hg : relativeGalois hu) : relativeGalois hv := by subst V; exact hg
  exact move he hs

end Relative

section Cyclotomic

variable (p : Nat.Primes) (n k : ℕ)

theorem level_roots (hk : k ≤ n+1) (y : QB) (hy : y ^ (p.val ^ k) = 1) :
    y ∈ cut (level p n) := by
  have h : y ^ (p.val ^ (n+1)) = 1 := by
    obtain ⟨a,ha⟩ := pow_dvd_pow p.val hk
    rw [ha,pow_mul,hy,one_pow]
  rw [cut_level]
  obtain ⟨i,_,hi⟩ := (primitive_zeta (pow_ne_zero (n+1) p.property.ne_zero)).eq_pow_of_pow_eq_one h
  rw [← hi]
  exact pow_mem (mem_adjoin_simple_self _ _) _


variable {M : IntermediateField ℚ QB} (h : cut (level p n) ≤ M)
    (hk : k ≤ n+1) (x : QB) {r : ℕ} (hx : x ^ (p.val ^ k) = (r : QB)) (hn : x ≠ 0)

include hk hx hn in
theorem level_root_power [FiniteDimensional ℚ M] (h : cut (level p n) ≤ M) :
    ∃ i ≤ k, relativeFinrank (root_le M x) = p.val ^ i := by
  let _ : NeZero (p.val ^ k) := ⟨pow_ne_zero k p.property.ne_zero⟩
  apply (Nat.dvd_prime_pow p.property).mp
  exact root_degree_dvd M x (fun y hy => h (level_roots p n k hk y hy)) hx hn

include hk hx hn in
theorem level_root_galois (hg : relativeGalois h) :
    relativeGalois (h.trans (root_le M x)) := by
  let _ := (cut_galois _ (level_lc p n)).2
  exact root_relative_galois x h hg (level_roots p n k hk) hx hn

include hk hx hn in
theorem level_root_degree [FiniteDimensional ℚ M]
    {b D : ℕ} (hb : n+1 ≤ b) (hd : relativeFinrank h ≤ D) :
    relativeFinrank (h.trans (root_le M x)) ≤ p.val ^ b * D := by
  let _ := (cut_galois _ (level_lc p n)).1
  obtain ⟨i,hi,he⟩ := level_root_power p n k hk x hx hn h
  rw [relative_mul h (root_le M x),he,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right p.property.pos (hi.trans (hk.trans hb))) hd

end Cyclotomic

end ECPoints.Curve.Record

#print axioms ECPoints.Curve.Record.root_degree_dvd
#print axioms ECPoints.Curve.Record.root_galois
#print axioms ECPoints.Curve.Record.root_unram
#print axioms ECPoints.Curve.Record.root_relative_galois
#print axioms ECPoints.Curve.Record.level_roots
#print axioms ECPoints.Curve.Record.level_root_power
#print axioms ECPoints.Curve.Record.level_root_galois
#print axioms ECPoints.Curve.Record.level_root_degree
