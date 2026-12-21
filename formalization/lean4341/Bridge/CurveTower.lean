import Bridge.CurveField

/-!
# The recording extension over each cyclotomic field

At level n+1 the base field is Q(ζ_{p^(n+1)}). When p does not divide
the residual image order, the residual image over each such field is
exactly its determinant kernel. This also identifies the intersection
of the torsion field and each cyclotomic field inside the fixed Q-bar.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Curve.Record
open OAI.NumberTheory.RankCircuits.XL North Reef
open Filter Module IntermediateField
open scoped Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)

/-- Level n+1, so the first level is the mod-p character. -/
def level : GQ →* (ZMod (p.val ^ (n+1)))ˣ :=
  (Units.map (PadicInt.toZModPow (n+1)).toMonoidHom).comp (cycl p)

def down : (ZMod (p.val ^ (n+1)))ˣ →* (ZMod p)ˣ :=
  ZMod.unitsMap (dvd_pow_self p.val (Nat.succ_ne_zero n))

theorem level_onto : Function.Surjective (level p n) := by
  intro a
  obtain ⟨g,_,hg⟩ := cycl_onto_mod p (n+1) a
  exact ⟨loc p g, Units.ext hg⟩

theorem level_mod (g : GQ) : down p n (level p n g) = cycl₁ p g := by
  apply Units.ext
  let d := dvd_pow_self p.val (by decide : (1 : ℕ) ≠ 0)
  let e := pow_dvd_pow p.val (Nat.succ_le_succ (Nat.zero_le n))
  let x := (cycl p g : ℤ_[p])
  rw [cycl₁_val, ← cast_toZModPow_one p]
  have h : ZMod.castHom e (ZMod (p.val ^ 1)) (PadicInt.toZModPow (n+1) x) =
      PadicInt.toZModPow 1 x :=
    PadicInt.cast_toZModPow 1 (n+1) (Nat.succ_le_succ (Nat.zero_le n)) x
  rw [← h]
  change _ = ((ZMod.castHom d (ZMod p)).comp (ZMod.castHom e (ZMod (p.val ^ 1))))
    (PadicInt.toZModPow (n+1) x)
  rw [ZMod.castHom_comp]
  rfl

theorem level_eq (g h : GQ) :
    level p n g = level p n h ↔
      g (North.zeta (p.val ^ (n+1))) = h (North.zeta (p.val ^ (n+1))) := by
  have hz := primitive_zeta (pow_ne_zero (n+1) p.property.ne_zero)
  rw [cycl_pow p g hz.pow_eq_one, cycl_pow p h hz.pow_eq_one]
  exact ⟨fun he => congrArg (fun a : (ZMod (p.val ^ (n+1)))ˣ =>
    North.zeta (p.val ^ (n+1)) ^ a.val.val) he, fun he => Units.ext (root_injective hz he)⟩

theorem level_lc : IsLocallyConstant (level p n) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [eventually_eval ℚ g (North.zeta (p.val ^ (n+1)))] with h he
  exact (level_eq p n h g).mpr he

theorem cut_level : cut (level p n) = ℚ⟮North.zeta (p.val ^ (n+1))⟯ := by
  let x := North.zeta (p.val ^ (n+1))
  apply le_antisymm
  · rw [← InfiniteGalois.fixedField_fixingSubgroup ℚ⟮x⟯]
    apply fixedField_le
    intro g hg
    rw [MonoidHom.mem_ker, ← map_one (level p n),level_eq]
    exact (mem_fixingSubgroup_iff _ g).mp hg x (mem_adjoin_simple_self _ _)
  · apply adjoin_simple_le_iff.mpr
    apply (mem_fixedField_iff _ x).mpr
    intro g hg
    exact (level_eq p n g 1).mp ((MonoidHom.mem_ker.mp hg).trans (map_one _).symm)

theorem down_card : Nat.card (down p n).ker = p.val ^ n := by
  have hs : Function.Surjective (down p n) := ZMod.unitsMap_surjective _
  have hc := (down p n).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hs, Subgroup.card_top,
    Nat.card_eq_fintype_card (α := (ZMod p)ˣ),ZMod.card_units_eq_totient,
    Nat.totient_prime p.property,
    Nat.card_eq_fintype_card (α := (ZMod (p.val ^ (n+1)))ˣ),ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ p.property] at hc
  exact Nat.mul_right_cancel (Nat.sub_pos_of_lt p.property.one_lt) hc

theorem level_degree :
    finrank ℚ (cut (level p n)) = p.val ^ n * (p.val - 1) := by
  rw [cut_degree _ (level_lc p n), MonoidHom.range_eq_top.mpr (level_onto p n),
    Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ p.property]

theorem level_pow (g : GQ) (hg : cycl₁ p g = 1) :
    level p n g ^ (p.val ^ n) = 1 := by
  let t : (down p n).ker := ⟨level p n g, MonoidHom.mem_ker.mpr ((level_mod p n g).trans hg)⟩
  have ht : t ^ Nat.card (down p n).ker = 1 := pow_card_eq_one'
  rw [down_card] at ht
  exact congrArg Subtype.val ht

theorem level_ker : (level p n).ker ≤ (cycl₁ p).ker := by
  intro g hg
  rw [MonoidHom.mem_ker, ← level_mod p n g,MonoidHom.mem_ker.mp hg,map_one]

theorem cut_first : cut (cycl₁ p) = ℚ⟮North.zeta p.val⟯ := by
  have h : (level p 0).ker = (cycl₁ p).ker := by
    apply le_antisymm (level_ker p 0)
    intro g hg
    exact MonoidHom.mem_ker.mpr (by
      simpa only [pow_zero,pow_one] using level_pow p 0 g (MonoidHom.mem_ker.mp hg))
  calc
    cut (cycl₁ p) = cut (level p 0) := congrArg fixedField h.symm
    _ = _ := by rw [cut_level,pow_one]

/-- The determinant-one subgroup of the actual residual image, as a
subgroup of linear automorphisms in the original coordinates. -/
def Delta : Subgroup (Module.End (ZMod p) (Leaf p))ˣ :=
  (residual E p).asGroupHom.range ⊓ (Units.map LinearMap.det).ker

theorem residual_det_unit (g : GQ) :
    Units.map LinearMap.det ((residual E p).asGroupHom g) = cycl₁ p g :=
  Units.ext (residual_det E p g)

theorem delta_iff (g : GQ) :
    (residual E p).asGroupHom g ∈ Delta E p ↔ cycl₁ p g = 1 := by
  rw [Delta,Subgroup.mem_inf, MonoidHom.mem_ker, residual_det_unit]
  exact and_iff_right ⟨g,rfl⟩

theorem restricted_first :
    (restricted E p (cycl₁ p)).range = Delta E p := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact (delta_iff E p g.val).mpr (MonoidHom.mem_ker.mp g.property)
  · rintro _ ⟨⟨g,rfl⟩,hg⟩
    have he : cycl₁ p g = 1 := (residual_det_unit E p g).symm.trans (MonoidHom.mem_ker.mp hg)
    exact ⟨⟨g,MonoidHom.mem_ker.mpr he⟩,rfl⟩

variable (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)

include hd in
/-- Kill the higher cyclotomic value by a p-power, then undo that power
on the residual element using its prime-to-p order. -/
theorem level_lift (g : GQ) (hg : cycl₁ p g = 1) :
    ∃ u : GQ, level p n u = 1 ∧
      (residual E p).asGroupHom u = (residual E p).asGroupHom g := by
  let t := (residual E p).asGroupHom.rangeRestrict g
  have hc : (p.val ^ n).Coprime (orderOf t) :=
    Nat.Coprime.of_dvd_right (orderOf_dvd_natCard t)
      ((p.property.coprime_iff_not_dvd.mpr hd).pow_left n)
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime hc
  refine ⟨(g ^ (p.val ^ n)) ^ m, ?_, ?_⟩
  · rw [map_pow, map_pow, level_pow p n g hg, one_pow]
  · rw [map_pow, map_pow]
    exact congrArg Subtype.val hm

include hd in
theorem restricted_level :
    (restricted E p (level p n)).range = Delta E p := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact (delta_iff E p g.val).mpr (MonoidHom.mem_ker.mp (level_ker p n g.property))
  · rw [← restricted_first]
    rintro _ ⟨g,rfl⟩
    obtain ⟨u,hu,he⟩ := level_lift E p n hd g.val (MonoidHom.mem_ker.mp g.property)
    exact ⟨⟨u,MonoidHom.mem_ker.mpr hu⟩,he⟩

/-- The field cut out by the actual E[p] representation. -/
abbrev torsionField := cut (residual E p).asGroupHom

theorem torsionField_fix (g : GQ) :
    g ∈ (torsionField E p).fixingSubgroup ↔
      ∀ x : geometric E, p.val • x = 0 → Bridge.action (variety E) ℚ g x = x := by
  rw [torsionField,cut_fixing _ (residual_lc E p),MonoidHom.mem_ker,← residual_one_iff]
  exact ⟨congrArg Units.val,fun h => Units.ext h⟩

theorem joint_field {A : Type*} [CommGroup A] (χ : GQ →* A) (hχ : IsLocallyConstant χ) :
    cut (joint E p χ) = torsionField E p ⊔ cut χ := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup (torsionField E p ⊔ cut χ),
      fixingSubgroup_sup, torsionField, cut_fixing _ (residual_lc E p), cut_fixing _ hχ]
  apply congrArg fixedField
  ext g
  rw [MonoidHom.mem_ker,Subgroup.mem_inf,MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact Prod.ext_iff

include hd in
theorem level_intersection :
    torsionField E p ⊓ cut (level p n) = cut (cycl₁ p) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_inf.mp hx
    apply (mem_fixedField_iff _ x).mpr
    intro g hg
    obtain ⟨u,hu,he⟩ := level_lift E p n hd g (MonoidHom.mem_ker.mp hg)
    have huv : u x = x := (mem_fixedField_iff _ x).mp hb u (MonoidHom.mem_ker.mpr hu)
    have ht : g * u⁻¹ ∈ (residual E p).asGroupHom.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
    have hx' := (mem_fixedField_iff _ x).mp ha _ ht
    calc
      g x = (g * u⁻¹) (u x) := by rw [← AlgEquiv.mul_apply, inv_mul_cancel_right]
      _ = x := by rw [huv, hx']
  · refine le_inf (fixedField_le ?_) (fixedField_le (level_ker p n))
    intro g hg
    rw [MonoidHom.mem_ker, ← residual_det_unit E p g,MonoidHom.mem_ker.mp hg,map_one]

include hd in
theorem cyclotomic_intersection :
    torsionField E p ⊓ ℚ⟮North.zeta (p.val ^ (n+1))⟯ = ℚ⟮North.zeta p.val⟯ := by
  rw [← cut_level,level_intersection E p n hd,cut_first]

section Relative

variable {A : Type*} [CommGroup A] (χ : GQ →* A)

theorem abelian_le_joint (hχ : IsLocallyConstant χ) :
    cut χ ≤ cut (joint E p χ) := by
  rw [joint_field E p χ hχ]
  exact le_sup_right

/-- The relative Galois group over the auxiliary field is the image of
the *restricted* residual representation. -/
def jointAut (hχ : IsLocallyConstant χ) :
    let _ := (inclusion (abelian_le_joint E p χ hχ)).toAlgebra
    (restricted E p χ).range ≃* Gal((cut (joint E p χ))/(cut χ)) := by
  let K := cut χ
  let L := cut (joint E p χ)
  let h := abelian_le_joint E p χ hχ
  let _ := (inclusion h).toAlgebra
  let _ : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq (fun a => ((inclusion h).commutes a).symm)
  let _ : IsScalarTower K L QB := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : IsGalois ℚ L := (cut_galois _ (joint_lc E p χ hχ)).2
  let _ : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let _ : IsGalois K QB := IsGalois.tower_top_of_isGalois ℚ K QB
  let e : χ.ker ≃* Gal(QB/K) :=
    (MulEquiv.subgroupCongr (cut_fixing χ hχ).symm).trans (fixingSubgroupEquiv K)
  let r : χ.ker →* Gal(L/K) := (AlgEquiv.restrictNormalHom L).comp e.toMonoidHom
  have hs : Function.Surjective r := (AlgEquiv.restrictNormalHom_surjective QB).comp e.surjective
  have hk : (restricted E p χ).ker = r.ker := by
    ext g
    have he : g.val ∈ L.fixingSubgroup ↔ r g = 1 := by
      rw [IntermediateField.mem_fixingSubgroup_iff,AlgEquiv.ext_iff]
      constructor
      · intro hf x
        exact Subtype.ext ((AlgEquiv.restrictNormal_commutes (e g) L x).trans
          (hf x.val x.property))
      · intro hf x hx
        exact (AlgEquiv.restrictNormal_commutes (e g) L ⟨x,hx⟩).symm.trans
          (congrArg Subtype.val (hf ⟨x,hx⟩))
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker, ← he,cut_fixing _ (joint_lc E p χ hχ),
      MonoidHom.mem_ker]
    exact ⟨fun hv => Prod.ext hv (MonoidHom.mem_ker.mp g.property),fun hv => congrArg Prod.fst hv⟩
  exact (QuotientGroup.quotientKerEquivRange (restricted E p χ)).symm.trans
    (QuotientGroup.liftEquiv _ hs hk)

end Relative

/-- The Galois group of K_{n+1}(E[p]) over K_{n+1}. -/
def levelAut (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range) :
    let _ := (inclusion (abelian_le_joint E p (level p n) (level_lc p n))).toAlgebra
    Gal((cut (joint E p (level p n)))/(cut (level p n))) ≃* Delta E p :=
  (jointAut E p (level p n) (level_lc p n)).symm.trans
    (MulEquiv.subgroupCongr (restricted_level E p n hd))

include hd in
theorem level_joint_degree :
    relativeFinrank (abelian_le_joint E p (level p n) (level_lc p n)) = Nat.card (Delta E p) := by
  let K := cut (level p n)
  let L := cut (joint E p (level p n))
  let h := abelian_le_joint E p (level p n) (level_lc p n)
  let _ := (inclusion h).toAlgebra
  let _ : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq (fun a => ((inclusion h).commutes a).symm)
  obtain ⟨_,_⟩ := cut_galois _ (joint_lc E p _ (level_lc p n))
  let _ : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let _ : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  exact (IsGalois.card_aut_eq_finrank K L).symm.trans
    (Nat.card_congr (levelAut E p n hd).toEquiv)

variable {ι : Type*} [Fintype ι] (z : ι → Cycle E p)

/-- A degree bound without independence or irreducibility. -/
theorem level_bound :
    relativeFinrank (abelian_le E p (level p n) z (level_lc p n)) ≤
      Nat.card (Delta E p) * p.val ^ (2 * Fintype.card ι) := by
  let _ := units_finite p
  have h : (restricted E p (level p n)).range ≤ Delta E p := by
    rintro _ ⟨g,rfl⟩
    exact (delta_iff E p g.val).mpr (MonoidHom.mem_ker.mp (level_ker p n g.property))
  have hb := Nat.card_le_card_of_injective _ (relative_injective E p (level p n) z)
  rw [Nat.card_prod,tuple_card] at hb
  rw [field_over_abelian E p _ z (level_lc p n)]
  exact hb.trans (Nat.mul_le_mul_right _ (Subgroup.card_le_of_le h))

variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z))

include hd hp hi hz in
theorem level_exact :
    relativeFinrank (abelian_le E p (level p n) z (level_lc p n)) =
      Nat.card (Delta E p) * p.val ^ (2 * Fintype.card ι) := by
  rw [field_over_abelian_exact E p _ z hp hi hz (level_lc p n),
    restricted_level E p n hd]

include hd hp hi hz in
theorem level_absolute :
    finrank ℚ (fieldOf E p (level p n) z) =
      p.val ^ n * (p.val - 1) * (Nat.card (Delta E p) * p.val ^ (2 * Fintype.card ι)) := by
  rw [← over_mul (abelian_le E p (level p n) z (level_lc p n)),
    level_degree,level_exact E p n hd z hp hi hz]

include hd hp hi hz in
theorem level_one (hm : Fintype.card ι = 1) :
    relativeFinrank (abelian_le E p (level p n) z (level_lc p n)) =
      Nat.card (Delta E p) * p.val ^ 2 := by
  rw [level_exact E p n hd z hp hi hz, hm,mul_one]

include hd hp hi hz in
theorem level_two (hm : Fintype.card ι = 2) :
    relativeFinrank (abelian_le E p (level p n) z (level_lc p n)) =
      Nat.card (Delta E p) * p.val ^ 4 := by
  rw [level_exact E p n hd z hp hi hz, hm]

end ECPoints.Curve.Record

#print axioms ECPoints.Curve.Record.cut_level
#print axioms ECPoints.Curve.Record.cut_first
#print axioms ECPoints.Curve.Record.level_degree
#print axioms ECPoints.Curve.Record.torsionField_fix
#print axioms ECPoints.Curve.Record.cyclotomic_intersection
#print axioms ECPoints.Curve.Record.joint_field
#print axioms ECPoints.Curve.Record.jointAut
#print axioms ECPoints.Curve.Record.restricted_level
#print axioms ECPoints.Curve.Record.levelAut
#print axioms ECPoints.Curve.Record.level_joint_degree
#print axioms ECPoints.Curve.Record.level_bound
#print axioms ECPoints.Curve.Record.level_exact
#print axioms ECPoints.Curve.Record.level_absolute
#print axioms ECPoints.Curve.Record.level_one
#print axioms ECPoints.Curve.Record.level_two
