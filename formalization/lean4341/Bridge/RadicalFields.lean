import Bridge.RadicalVector

/-!
# Actual radical fields and the relative intersection index

The relative Galois group of a compositum can be computed as the
joint image. The common field degree is the index of the image of
one kernel under the other projection. This handles the non-disjoint
case without any linear disjointness hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix IntermediateField Selmer
open scoped MatrixGroups Matrix
namespace ECPoints.Curve.Record.Kummer

section Index

variable {K J R : IntermediateField ℚ QB}

/-- One finite extension is sufficient to make the generated subgroup closed. -/
theorem fixing_inf (J R : IntermediateField ℚ QB) [FiniteDimensional ℚ J] :
    (J ⊓ R).fixingSubgroup = J.fixingSubgroup ⊔ R.fixingSubgroup := by
  let D := J.fixingSubgroup ⊔ R.fixingSubgroup
  have ho : IsOpen (D : Set GQ) := Subgroup.isOpen_mono le_sup_left (fixingSubgroup_isOpen J)
  have he : fixedField D = J ⊓ R := by
    apply le_antisymm
    · exact le_inf ((fixedField_le le_sup_left).trans_eq
        (InfiniteGalois.fixedField_fixingSubgroup J))
        ((fixedField_le le_sup_right).trans_eq (InfiniteGalois.fixedField_fixingSubgroup R))
    · rw [← InfiniteGalois.fixedField_fixingSubgroup (J ⊓ R)]
      exact fixedField_le (sup_le (fixingSubgroup_le inf_le_left)
        (fixingSubgroup_le inf_le_right))
  rw [← he]
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨D, D.isClosed_of_isOpen ho⟩

theorem degree_one_iff [FiniteDimensional ℚ K] (h : K ≤ J) :
    relativeFinrank h = 1 ↔ J = K := by
  rw [relative_index,Subgroup.relIndex_eq_one]
  constructor
  · intro hl
    exact le_antisymm ((InfiniteGalois.fixedField_fixingSubgroup J).symm.trans_le
      ((fixedField_le hl).trans_eq (InfiniteGalois.fixedField_fixingSubgroup K))) h
  · intro he
    exact fixingSubgroup_le he.le

variable [FiniteDimensional ℚ K] {L A : Type*} [Group L] [Group A]
  (r : K.fixingSubgroup →* L) (κ : K.fixingSubgroup →* A)
  (hJ : K ≤ J) (hR : K ≤ R)
  (hr : r.ker = J.fixingSubgroup.subgroupOf K.fixingSubgroup)
  (hκ : κ.ker = R.fixingSubgroup.subgroupOf K.fixingSubgroup)

include hr hκ in
theorem compositum_index :
    relativeFinrank (hJ.trans (le_sup_left : J ≤ J ⊔ R)) =
      Nat.card (r.prod κ).range := by
  rw [relative_index, Subgroup.relIndex,fixingSubgroup_sup,← Subgroup.index_ker]
  apply congrArg Subgroup.index
  ext g
  rw [Subgroup.mem_subgroupOf,Subgroup.mem_inf, MonoidHom.mem_ker,
    MonoidHom.prod_apply, Prod.ext_iff]
  change _ ↔ r g = 1 ∧ κ g = 1
  rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker,hr,hκ]
  rfl

include hr hκ in
theorem common_index [FiniteDimensional ℚ J] (hs : Function.Surjective κ) :
    relativeFinrank (le_inf hJ hR) = (r.ker.map κ).index := by
  rw [relative_index, Subgroup.relIndex, fixing_inf,
    ← Subgroup.index_comap_of_surjective (r.ker.map κ) hs, Subgroup.comap_map_eq, hr, hκ]
  apply congrArg Subgroup.index
  apply Subgroup.map_injective (f := K.fixingSubgroup.subtype) Subtype.val_injective
  rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le (fixingSubgroup_le hJ),
    Subgroup.map_subgroupOf_eq_of_le (fixingSubgroup_le hR),
    Subgroup.map_subgroupOf_eq_of_le (sup_le (fixingSubgroup_le hJ) (fixingSubgroup_le hR))]

end Index


section Radical

variable (p : Nat.Primes) (n k : ℕ) (B : Finset Nat.Primes)

def radicals : IntermediateField ℚ QB :=
  cut (level p n) ⊔ IntermediateField.adjoin ℚ (Set.range fun i : B => Mode.root p k i.val)

theorem radicals_le : cut (level p n) ≤ radicals p n k B := le_sup_left

theorem radicals_finite : FiniteDimensional ℚ (radicals p n k B) := by
  let _ := (cut_galois _ (level_lc p n)).1
  let S := Set.range fun i : B => Mode.root p k i.val
  let _ : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  exact IntermediateField.finiteDimensional_sup _ _

theorem fixing_radicals (g : GQ) :
    g ∈ (radicals p n k B).fixingSubgroup ↔
      g ∈ BaseGal p n ∧ ∀ i : B, g (Mode.root p k i.val) = Mode.root p k i.val := by
  rw [radicals,fixingSubgroup_sup,Subgroup.mem_inf,IntermediateField.mem_fixingSubgroup_iff
    (IntermediateField.adjoin ℚ _)]
  apply and_congr_right
  intro _
  refine ⟨fun h i => h _ (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩),fun h y hy => ?_⟩
  apply IntermediateField.adjoin_induction ℚ (p := fun z _ => g z = z) _ _ _ _ _ hy
  · rintro a ⟨i,rfl⟩
    exact h i
  · exact g.commutes
  · intro a b _ _ ha hb
    rw [map_add,ha,hb]
  · intro a _ ha
    rw [map_inv₀,ha]
  · intro a b _ _ ha hb
    rw [map_mul,ha,hb]

theorem radicals_galois (hk : k ≤ n+1) : IsGalois ℚ (radicals p n k B) := by
  let _ := (cut_galois _ (level_lc p n)).2
  have hN := (InfiniteGalois.normal_iff_isGalois (cut (level p n))).mpr inferInstance
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  constructor
  intro g hg h
  obtain ⟨hg',hfix⟩ := (fixing_radicals p n k B g).mp hg
  refine (fixing_radicals p n k B _).mpr ⟨hN.conj_mem g hg' h, fun i => ?_⟩
  have hn := radical_nonzero (fun j => j) (Mode.root p k) (Mode.root_pow p k) i.val
  have hr := root_galois _ _ (level_roots p n k hk) (Mode.root_pow p k i.val) hn
  have hR := (InfiniteGalois.normal_iff_isGalois _).mpr hr
  exact ((fixing_root _ _ _).mp
    (hR.conj_mem g ((fixing_root _ _ _).mpr ⟨hg',hfix i⟩) h)).2

theorem labels_ker (hk : k ≤ n+1) : (labels p n k hk B).ker =
    (radicals p n k B).fixingSubgroup.subgroupOf (BaseGal p n) := by
  ext g
  rw [MonoidHom.mem_ker,Subgroup.mem_subgroupOf,fixing_radicals,and_iff_right g.property]
  constructor
  · intro h i
    have hn := radical_nonzero (fun j => j) (Mode.root p k) (Mode.root_pow p k) i.val
    exact (div_eq_one_iff_eq hn).mp (congrArg Units.val
      (congrArg Subtype.val (congrFun h i)))
  · intro h
    funext i
    have hn := radical_nonzero (fun j => j) (Mode.root p k) (Mode.root_pow p k) i.val
    exact Subtype.ext (Units.ext ((div_eq_one_iff_eq hn).mpr (h i)))

theorem radicals_degree (hk : k ≤ n+1) (hp : 3 ≤ p.val) :
    relativeFinrank (radicals_le p n k B) = (p.val ^ k) ^ B.card := by
  let _ := (cut_galois _ (level_lc p n)).1
  rw [relative_index,Subgroup.relIndex,← labels_ker p n k B hk,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (labels_onto p n k hk B hp),
    Nat.card_congr Subgroup.topEquiv.toEquiv,labels_card,
    Nat.card_eq_fintype_card,Fintype.card_coe]

end Radical


section Compositum

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (B : Finset Nat.Primes)

/-- The torsion field after adjoining the cyclotomic base. -/
abbrev linearField := cut (joint E p (level p n))

theorem linear_le : cut (level p n) ≤ linearField E p n :=
  abelian_le_joint E p _ (level_lc p n)

theorem special_ker : (special E p n).ker =
    (linearField E p n).fixingSubgroup.subgroupOf (BaseGal p n) := by
  ext g
  rw [MonoidHom.mem_ker,Subgroup.mem_subgroupOf,linearField,joint_field E p _ (level_lc p n),
    fixingSubgroup_sup,Subgroup.mem_inf,and_iff_left g.property,torsionField,
    cut_fixing _ (residual_lc E p),MonoidHom.mem_ker]
  constructor
  · intro h
    apply Units.ext
    exact (congrArg Matrix.toLin' (congrArg Subtype.val h)).trans Matrix.toLin'_one
  · intro h
    apply Subtype.ext
    apply Matrix.toLin'.injective
    exact (congrArg Units.val h).trans Matrix.toLin'_one.symm

abbrev total := linearField E p n ⊔ radicals p n k B
abbrev common := linearField E p n ⊓ radicals p n k B

theorem total_le : cut (level p n) ≤ total E p n k B :=
  (linear_le E p n).trans le_sup_left

theorem common_le : cut (level p n) ≤ common E p n k B :=
  le_inf (linear_le E p n) (radicals_le p n k B)

theorem total_finite : FiniteDimensional ℚ (total E p n k B) := by
  let _ := (cut_galois _ (joint_lc E p _ (level_lc p n))).1
  let _ := radicals_finite p n k B
  exact IntermediateField.finiteDimensional_sup _ _

theorem total_galois (hk : k ≤ n+1) : IsGalois ℚ (total E p n k B) := by
  let _ := (cut_galois _ (joint_lc E p _ (level_lc p n))).2
  let _ := radicals_galois p n k B hk
  infer_instance

abbrev pair (hk : k ≤ n+1) := (special E p n).prod (labels p n k hk B)

theorem total_degree (hk : k ≤ n+1) :
    relativeFinrank (total_le E p n k B) = Nat.card (pair E p n k B hk).range := by
  let _ := (cut_galois _ (level_lc p n)).1
  exact compositum_index _ _ (linear_le E p n) (special_ker E p n) (labels_ker p n k B hk)

theorem common_degree (hk : k ≤ n+1) (hp : 3 ≤ p.val) :
    relativeFinrank (common_le E p n k B) =
      ((special E p n).ker.map (labels p n k hk B)).index := by
  let _ := (cut_galois _ (level_lc p n)).1
  let _ := (cut_galois _ (joint_lc E p _ (level_lc p n))).1
  exact common_index _ _ (linear_le E p n) (radicals_le p n k B)
    (special_ker E p n) (labels_ker p n k B hk)
    (labels_onto p n k hk B hp)

theorem common_eq_iff (hk : k ≤ n+1) (hp : 3 ≤ p.val) :
    common E p n k B = cut (level p n) ↔
      (special E p n).ker.map (labels p n k hk B) = ⊤ := by
  let _ := (cut_galois _ (level_lc p n)).1
  rw [← degree_one_iff (common_le E p n k B),common_degree E p n k B hk hp,
    Subgroup.index_eq_one]

/-- Above three, the intersection is exactly the cyclotomic base. -/
theorem common_eq_of_ge_five (hk : k ≤ n+1) (hp : 5 ≤ p.val)
    (hf : Function.Surjective (residual E p).asGroupHom) :
    common E p n k B = cut (level p n) := by
  let _ := (cut_galois _ (level_lc p n)).1
  let _ := radicals_finite p n k B
  have hs := special_onto E p n (by omega) hf
  have hi := common_index _ _ (radicals_le p n k B) (linear_le E p n)
    (labels_ker p n k B hk) (special_ker E p n) hs
  rw [perfect_lifts hp _ hs,Subgroup.index_top] at hi
  exact (inf_comm _ _).trans ((degree_one_iff _).mp hi)

end Compositum


section RelativeGroup

theorem image_aut {K L : IntermediateField ℚ QB} {A : Type*} [Group A]
    (h : K ≤ L) [IsGalois ℚ L] (b : K.fixingSubgroup →* A)
    (hb : b.ker = L.fixingSubgroup.subgroupOf K.fixingSubgroup) :
    let _ := (inclusion h).toAlgebra
    ∃ e : b.range ≃* Gal(L/K), ∀ (g : K.fixingSubgroup) (x : L),
      (e (b.rangeRestrict g) x).val = g.val x.val := by
  let _ := (inclusion h).toAlgebra
  let _ : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq (fun a => ((inclusion h).commutes a).symm)
  let _ : IsScalarTower K L QB := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  let _ : IsGalois K QB := IsGalois.tower_top_of_isGalois ℚ K QB
  let f := fixingSubgroupEquiv K
  let r : K.fixingSubgroup →* Gal(L/K) := (AlgEquiv.restrictNormalHom L).comp f.toMonoidHom
  have hs : Function.Surjective r := (AlgEquiv.restrictNormalHom_surjective QB).comp f.surjective
  have hk : b.ker = r.ker := by
    rw [hb]
    ext g
    rw [Subgroup.mem_subgroupOf,IntermediateField.mem_fixingSubgroup_iff,
      MonoidHom.mem_ker,AlgEquiv.ext_iff]
    constructor
    · intro hf x
      exact Subtype.ext ((AlgEquiv.restrictNormal_commutes (f g) L x).trans
        (hf x.val x.property))
    · intro hf x hx
      exact (AlgEquiv.restrictNormal_commutes (f g) L ⟨x,hx⟩).symm.trans
        (congrArg Subtype.val (hf ⟨x,hx⟩))
  let e := QuotientGroup.quotientKerEquivRange b
  refine ⟨e.symm.trans (QuotientGroup.liftEquiv _ hs hk), ?_⟩
  intro g x
  have he : e (QuotientGroup.mk g) = b.rangeRestrict g := rfl
  rw [← he,MulEquiv.trans_apply,MulEquiv.symm_apply_apply,QuotientGroup.liftEquiv_mk]
  exact AlgEquiv.restrictNormal_commutes (f g) L x

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (B : Finset Nat.Primes) (hk : k ≤ n+1)

theorem pair_ker : (pair E p n k B hk).ker =
    (total E p n k B).fixingSubgroup.subgroupOf (BaseGal p n) := by
  ext g
  rw [Subgroup.mem_subgroupOf,total,fixingSubgroup_sup,Subgroup.mem_inf,pair,
    MonoidHom.mem_ker,MonoidHom.prod_apply,Prod.ext_iff]
  change (special E p n g = 1 ∧ labels p n k hk B g = 1) ↔ _
  rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker,special_ker,labels_ker]
  rfl

/-- The precise Galois group over the base, including compatibility
of the equivalence with the action on every element of the field. -/
theorem pair_aut :
    let _ := (inclusion (total_le E p n k B)).toAlgebra
    ∃ e : (pair E p n k B hk).range ≃* Gal((total E p n k B)/(cut (level p n))),
      ∀ (g : BaseGal p n) (x : total E p n k B),
      (e ((pair E p n k B hk).rangeRestrict g) x).val = g.val x.val := by
  let _ := total_galois E p n k B hk
  exact image_aut _ _ (pair_ker E p n k B hk)

end RelativeGroup

#print axioms fixing_inf
#print axioms common_index
#print axioms radicals_degree
#print axioms total_finite
#print axioms total_galois
#print axioms common_degree
#print axioms common_eq_of_ge_five
#print axioms pair_aut

end ECPoints.Curve.Record.Kummer
