module

public import MRField.Release.Bridge.TwoKummer
public import OAI.NumberTheory.Transcendence.Arith.LocalCoh.Cup
import OAI.NumberTheory.Transcendence.Arith.CFT.Globalize
import OAI.NumberTheory.Transcendence.Arith.Place.Log
import OAI.NumberTheory.Transcendence.Arith.CFT.LocalIndex

/- Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI.NumberTheory.Transcendence.Arith.LocalCoh.Cup
   Apache License 2.0. Modified here to separate the coefficient prime
   from the residue characteristic of the local field. -/

@[expose] public noncomputable section
namespace ECPoints.Local.FieldBase
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Representation Module Filter Function Multiplicative IntermediateField
open scoped Topology
open OAI.NumberTheory.Transcendence.Arith.LocalCoh.Base
variable {G : Type} [Group G] [TopologicalSpace G]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (b : FieldBase p ℓ G)
local notation "k" => ZMod p

private lemma small_exp :
    ∃ f : b.K → b.Kˣ, ∃ r : ℝ, 0 < r ∧
      (∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y) ∧
      Set.InjOn f (Metric.ball 0 r) ∧
      (∀ t > 0, f '' Metric.ball 0 t ∈ 𝓝 1) ∧
      (∀ x, ‖x‖ < r → ‖(f x).val‖ = 1) ∧
      (∀ g : b.K →+* b.K, Isometry g → ∀ x, ‖x‖ < r → g (f x) = f (g x)) := by
  obtain ⟨F,_,h,_⟩ := CFT.globalize (ι ℓ) (H := b.σ.range) b.op.isOpen_range
    (A := Units ℤ) 1 (by simp)
  have e : b.K = localField F (ι ℓ) := by rw [K,h,fixedField_localGal]
  let l := (equivOfEq e).trans (completionEquiv F (ι ℓ)).symm
  have li : Isometry l := isometry_algHom l.toAlgHom
  have si : Isometry l.symm := by
    intro x y; rw [← li.edist_eq,l.apply_symm_apply,l.apply_symm_apply]
  have n := li.norm_map_of_map_zero (map_zero l)
  have ns := si.norm_map_of_map_zero (map_zero l.symm)
  let u := Units.mapEquiv l.toMulEquiv
  let v := pPlace F (ι ℓ)
  obtain ⟨f,r,hr,a,i,o,g⟩ := v.val.exists_small_equivariant_exp
  refine ⟨fun x => u.symm (f (l x)), r,hr, fun x y hx hy => ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce; erw [map_add,a _ _ ((n x).trans_lt hx) ((n y).trans_lt hy),map_mul]
  · simp only [Set.InjOn,mem_ball_zero_iff] at *
    intro x hx y hy hxy
    exact l.injective (i ((n x).trans_lt hx) ((n y).trans_lt hy) (u.symm.injective hxy))
  · intro t ht
    have cu : Continuous u := Units.continuous_map li.continuous
    refine mem_of_superset (cu.continuousAt (x := 1) (by rw [map_one]; exact o t ht)) ?_
    rintro x ⟨y,hy,hxy⟩
    refine ⟨l.symm y, mem_ball_zero_iff.mpr ((ns y).trans_lt (mem_ball_zero_iff.mp hy)), ?_⟩
    beta_reduce; erw [l.apply_symm_apply,hxy,u.symm_apply_apply]
  · exact fun x hx => (ns _).trans
      (g _ ((n x).trans_lt hx) (RingHom.id _) isometry_id).2
  · intro σ hσ x hx
    have hz := (g _ ((n x).trans_lt hx)
      (l.toRingHom.comp (σ.comp l.symm.toRingHom)) (li.comp (hσ.comp si))).1
    change l (σ (l.symm _)) = (f (l (σ (l.symm (l x))))).val at hz
    rw [l.symm_apply_apply] at hz
    exact (l.eq_symm_apply).mpr hz

section Norm

variable (y : Z (trivR (ZMod p) G))

private lemma surj_asHom (hy : y ≠ 0) : Surjective (asHom y) := by
  have : Fact (Nat.card (Multiplicative k)).Prime :=
    ⟨by change (Nat.card k).Prime; rw [Nat.card_zmod]; exact Fact.out⟩
  apply MonoidHom.range_eq_top.mp
  refine (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left fun h => hy ?_
  ext g
  exact (Subgroup.mem_bot (x := asHom y g)).mp (by rw [← h]; exact ⟨g,rfl⟩)

private lemma op_ker : IsOpen ((asHom y).ker : Set G) :=
  y.prop.1.isOpen_fiber 0

private lemma inv_mem_ker (g h) : g⁻¹*h ∈ (asHom y).ker ↔ y.val g = y.val h := by
  rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
  rfl

/-- We represent norms by products of equivariant families. -/
def IsNorm (v : (Qpbar ℓ)ˣ) : Prop :=
  ∃ t : k → (Qpbar ℓ)ˣ,
    (∀ g i, b.act g (t i) = t (i + y.val g)) ∧ (∏ i, t i) = v

lemma prod_iff
    (s : k → G) (hs : ∀ i, y.val (s i) = i) (v) :
    b.IsNorm y v ↔ ∃ x, (∀ g, y.val g = 0 → b.act g x = x) ∧
      (∏ i, b.act (s i) x) = v := by
  constructor
  · rintro ⟨t,a,rfl⟩
    exact ⟨t 0, fun g h => by rw [a,h,zero_add], by simp [a,hs]⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,fun g i => ?_,rfl⟩
    rw [← MulAut.mul_apply,← map_mul]
    apply (b.act ((s (i + y.val g))⁻¹)).injective
    rw [← MulAut.mul_apply,← MulAut.mul_apply,← map_mul,← map_mul,inv_mul_cancel,map_one]
    exact hx _ ((inv_mem_ker y _ _).mpr (by rw [asHom_add,hs,hs,add_comm]))

private lemma norm_index (hy : y ≠ 0) :
    ∃ N : Subgroup b.Kˣ, N.index = p ∧ ∀ x, b.IsNorm y (b.inc x) ↔ x ∈ N := by
  let S := (asHom y).ker
  let L := b.sub S (op_ker y)
  have hkl : b.K ≤ L.K := by
    intro x hx
    rw [L.mem_K]
    exact fun g => (b.mem_K x).mp hx g
  let : NormedAlgebra b.K L.K :=
    { (inclusion hkl).toAlgebra with
      norm_smul_le := fun x y => le_of_eq (show ‖x.val * y.val‖ = _ from norm_mul ..) }
  have : IsScalarTower ℚ_[ℓ] b.K L.K := .of_algebraMap_eq fun _ => rfl
  have hp : S.index = p := by
    unfold S
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (surj_asHom y hy)]
    simp
  have r : finrank b.K L.K = p := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ_[ℓ]) (M := b.K))
    rw [Module.finrank_mul_finrank, b.finrank_K, L.finrank_K]
    simp only [L,sub]
    rw [Base.deg_sub,hp,mul_comm]
  have : FiniteDimensional b.K L.K :=
    .of_finrank_pos (by rw [r]; exact NeZero.pos _)
  have stay (g) (x : L.K) : b.σ g x ∈ L.K := by
    rw [L.mem_K]
    rintro ⟨h,hh⟩
    have q : g⁻¹ * h * g ∈ S := Subgroup.Normal.conj_mem' (inferInstance : S.Normal) _ hh _
    change b.σ h (b.σ g x) = _
    have hx := (L.mem_K _).mp x.prop ⟨_, q⟩
    change b.σ (g⁻¹ * h * g) x = _ at hx
    apply (b.σ (g⁻¹)).injective
    simpa [AlgEquiv.mul_apply] using hx
  let f (g) : Gal(L.K/b.K) :=
    { toFun := fun x => ⟨_,stay g x⟩
      invFun := fun x => ⟨_,stay g⁻¹ x⟩
      left_inv := fun x => Subtype.ext (show b.σ g⁻¹ (b.σ g x) = x by simp)
      right_inv := fun x => Subtype.ext (show b.σ g (b.σ g⁻¹ x) = x by simp)
      map_mul' := fun x z => Subtype.ext (map_mul (b.σ g) x.val z.val)
      map_add' := fun x z => Subtype.ext (map_add (b.σ g) x.val z.val)
      commutes' := fun x => Subtype.ext ((b.mem_K _).mp x.prop g) }
  choose s hs using (show Surjective y.val from surj_asHom y hy)
  have hi : Injective (f ∘ s) := by
    intro i j (h : f (s i) = f (s j))
    rw [← hs i,← hs j]
    apply (inv_mem_ker ..).mp
    have hx : b.σ ((s i)⁻¹ * s j) ∈ L.K.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have q : b.σ (s i) x = b.σ (s j) x :=
        congrArg Subtype.val (DFunLike.congr_fun h ⟨x,hx⟩)
      simp [← q]
    rw [L.fixing] at hx
    obtain ⟨⟨g,hg⟩,he⟩ := hx
    rwa [← show g = _ from b.op.injective he]
  have cn : Nat.card Gal(L.K/b.K) = p :=
    le_antisymm (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le.trans r.le)
      (by simpa using Nat.card_le_card_of_injective _ hi)
  have : IsGalois b.K L.K := IsGalois.of_card_aut_eq_finrank _ _ (cn.trans r.symm)
  have : IsCyclic Gal(L.K/b.K) := isCyclic_of_prime_card cn
  have := FiniteDimensional.proper ℚ_[ℓ] b.K
  have := FiniteDimensional.proper ℚ_[ℓ] L.K
  let norm := Units.map (Algebra.norm b.K (S := L.K))
  refine ⟨norm.range, ?_, ?_⟩
  · obtain ⟨exp,t,ht,a,i,o,n,g⟩ := L.small_exp
    exact (CFT.nonarch_index _ _ IsUltrametricDist.norm_add_le_max exp t ht a i o n
      (fun σ => g σ.toRingHom (isometry_algHom σ.toAlgHom))).trans r
  have hb : Bijective (f ∘ s) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hi,by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,cn,Nat.card_zmod]⟩
  have nf (z) : b.inc (norm z) = ∏ i, b.act (s i) (L.inc z) := by
    apply Units.ext
    rw [Units.coe_prod]
    change L.K.val ((algebraMap b.K L.K) (Algebra.norm b.K z.val)) = _
    rw [Algebra.norm_eq_prod_automorphisms,map_prod]
    exact (Fintype.prod_equiv (Equiv.ofBijective _ hb) _ _ (fun _ => rfl)).symm
  intro x
  rw [b.prod_iff y s hs]
  constructor
  · rintro ⟨z,hz,ez⟩
    obtain ⟨u,rfl⟩ := (L.range_inc (x := z)).mpr (fun g => hz g g.prop)
    exact ⟨u,b.inj_inc ((nf u).trans ez)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨L.inc u, fun g hg => L.act_inc (⟨g,hg⟩ : S) u, (nf u).symm⟩

private lemma null_imp [IsTopologicalGroup G] (hy : y ≠ 0)
    {z α} (h : b.Wit z α)
    (hn : cup b.T z y = 0) :
    b.IsNorm y (α ^ p) := by
  obtain ⟨v,hv,av⟩ := (cup_zero ..).mp hn
  let u g := root ℓ p (v g)
  have a (g j) :
      b.act g (u j) * u g / u (g*j) = root ℓ p (y.val j • z.val g) := by
    dsimp only [u]
    rw [← av,b.act_root,← AddChar.map_add_eq_mul,sub_add_eq_add_sub,
      AddChar.map_sub_eq_div]
  have aj (g j) (hj : y.val j = 0) : u (g*j) = b.act g (u j) * u g :=
    (div_eq_one.mp ((a g j).trans (by simp [hj]))).symm
  let S := (asHom y).ker
  obtain ⟨d,hd⟩ := (b.sub S (op_ker y)).h90
    (x := fun g => u g)
    ((hv.comp (root ℓ p)).comp_continuous continuous_subtype_val)
    (fun g j => aj g j j.prop)
  let f g := u g / b.act g d * d
  have kf (g j) :
      b.act g (f j) * f g / f (g*j) = root ℓ p (y.val j • z.val g) := by
    rw [← a]
    dsimp [f]
    rw [map_mul,map_div,map_mul,MulAut.mul_apply]
    apply Additive.ofMul.injective
    simp only [ofMul_div, ofMul_mul]
    abel
  have t0 (j) (hj : y.val j = 0) : f j = 1 := by
    have h0 : u j = b.act j d / d := hd (⟨j,hj⟩ : S)
    dsimp only [f]
    rw [h0,div_right_comm,div_self',div_mul_cancel]
  have rel (g j) (e : y.val g = y.val j) : f g = f j := by
    have q : y.val (g⁻¹*j) = 0 := (inv_mem_ker ..).mpr e
    have w := kf g (g⁻¹*j)
    rw [t0 _ q,map_one,one_mul,mul_inv_cancel_left,q,zero_smul,
      AddChar.map_zero_eq_one,div_eq_one] at w
    exact w
  choose s hs using (show Surjective y.val from surj_asHom y hy)
  let t := α / f (s 1)
  have et (g) : b.act g t = α * f g / f (g * s 1) := by
    have w := kf g (s 1)
    rw [hs,one_smul,h g] at w
    dsimp only [t]
    rw [map_div, ← div_mul_cancel (b.act g α) α, ← w]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [b.prod_iff y s hs]
  refine ⟨t,fun g hg => ?_,?_⟩
  · rw [et,t0 g hg,mul_one,rel (g*s 1) (s 1) (by rw [asHom_add,hg,zero_add])]
  · simp_rw [et]
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ZMod.card]
    have eq : (∏ i, f (s i * s 1)) = ∏ i, f (s i) :=
      Fintype.prod_equiv (Equiv.addRight 1) _ _ (fun i =>
        rel _ _ (by rw [asHom_add,hs,hs,hs]; rfl))
    rw [eq,mul_div_cancel_right]

private lemma roots_norm {t : k → (Qpbar ℓ)ˣ} {α}
    (h : (∏ i, t i) = α ^ p) :
    ∃ u : k → (Qpbar ℓ)ˣ, (∀ i, u i ^ p = t i) ∧ (∏ i, u i) = α := by
  choose u hu using fun i => (show ∃ x, x ^ p = t i from FieldBase.surj_pow (t i))
  let a := α / ∏ i, u i
  have ha : a ^ p = 1 := by simp only [a, div_pow,← Finset.prod_pow, hu,h,div_self']
  refine ⟨fun i => (if i = 0 then a else 1) * u i, fun i => ?_,?_⟩
  · rw [mul_pow,hu]; split <;> simp [ha]
  · simp only [Finset.prod_mul_distrib]
    simp [a]

lemma null_iff [IsTopologicalGroup G] (hy : y ≠ 0)
    {z α} (h : b.Wit z α) :
    cup b.T z y = 0 ↔ b.IsNorm y (α ^ p) := by
  refine ⟨null_imp b y hy h,?_⟩
  rintro ⟨t,ht,eq⟩
  obtain ⟨u,hu,eu⟩ := roots_norm eq
  have q (g i) : (b.act g (u i) / u (i + y.val g)) ^ p = 1 := by
    rw [div_pow, ← map_pow,hu,hu,ht,div_self']
  choose x hx using fun g i => exists_root ℓ _ (q g i)
  have lx (i) : Continuous (fun g => x g i) := by
    refine IsLocallyConstant.continuous (.desc _ _ ?_ (inj_root ℓ p))
    simp_rw [Function.comp_def,hx]
    exact (b.lc_act (u i)).div (y.prop.1.comp (fun a => u (i+a)))
  have mul (g j i) : x (g*j) i = b.T g (x j i) + x g (i + y.val j) := by
    apply inj_root ℓ p
    rw [hx,AddChar.map_add_eq_mul, ← b.act_root,hx,hx,map_div,map_mul,MulAut.mul_apply,
      asHom_add,div_mul_div_cancel, add_comm (y.val g) _,add_assoc]
  have sum (g) : (∑ i, x g i) = z.val g := by
    apply inj_root ℓ p
    have h' (s : Finset k) : root ℓ p (∑ i ∈ s, x g i) =
        ∏ i ∈ s, root ℓ p (x g i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => rw [Finset.sum_insert hi, AddChar.map_add_eq_mul, ih, Finset.prod_insert hi]
    rw [h',h g]
    simp_rw [hx]
    rw [Finset.prod_div_distrib, ← map_prod,
      show ∏ i, u (i + y.val g) = ∏ i, u i from Equiv.prod_comp (Equiv.addRight _) u, eu]
  rw [cup_zero]
  refine ⟨fun g => ∑ i, i • x g i, (IsLocallyConstant.iff_continuous _).mpr
    (continuous_finsetSum _ fun i _ => (lx i).const_smul i), ?_⟩
  intro g j
  have t : ∑ i, i • x g (i + y.val j) = ∑ i, (i - y.val j) • x g i :=
    Fintype.sum_equiv (Equiv.addRight (y.val j)) _ _ (fun i => by simp)
  simp only [map_sum,mul,smul_add,map_smul,Finset.sum_add_distrib,t,sub_smul,
    Finset.sum_sub_distrib,← Finset.smul_sum,sum]
  abel

end Norm

/-- Rank one for cup with a fixed nonzero additive character. -/
lemma card_cup [IsTopologicalGroup G] {y : Z (trivR k G)} (hy : y ≠ 0) :
    Nat.card ((cup b.T).flip y).range = p := by
  obtain ⟨N,hN,e⟩ := b.norm_index y hy
  choose a ha using fun x : b.R =>
    (show ∃ a, b.inc a = x.val ^ p from x.prop)
  let f := MonoidHom.mk' a (fun x y => b.inj_inc (by rw [map_mul,ha,ha,ha]; exact mul_pow ..))
  have hf : Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := FieldBase.surj_pow (p := p) (b.inc z)
    exact ⟨⟨x,z,hx.symm⟩, b.inj_inc ((ha _).trans hx)⟩
  let l := (cup b.T).flip y
  let i := AddMonoidHom.toMultiplicative l.rangeRestrict.toAddMonoidHom
  have hi : Surjective i := LinearMap.range_eq_top.mp l.range_rangeRestrict
  have h : (i.comp b.kum).ker = N.comap f := by
    ext x
    rw [MonoidHom.mem_ker]
    change l.rangeRestrict (b.kum x).toAdd = 0 ↔ f x ∈ N
    rw [Subtype.ext_iff, ← e,show b.inc (f x) = _ from ha x]
    exact b.null_iff y hy (b.kum_wit x)
  have t := Subgroup.index_comap_of_surjective (f := i.comp b.kum) ⊥ (hi.comp b.surj_kum)
  rw [MonoidHom.comap_bot,h,Subgroup.index_comap_of_surjective _ hf,hN,Subgroup.index_bot] at t
  exact t.symm

lemma cup_ne [IsTopologicalGroup G] {y : Z (trivR k G)} (hy : y ≠ 0) :
    ∃ x, cup b.T x y ≠ 0 := by
  by_contra! h
  have e : (cup b.T).flip y = 0 := LinearMap.ext h
  have t := b.card_cup hy
  rw [e,LinearMap.range_zero,Nat.card_unique] at t
  exact (Fact.out : p.Prime).ne_one t.symm


lemma pair [IsTopologicalGroup G] (b : FieldBase p ℓ G)
    (h : b.T = trivR k G) :
    ∃ L : Dual k (H (trivR k G)),
      ∀ x, (∀ y, L (cup (trivR k G) x y) = 0) → x = 0 := by
  have ne := @FieldBase.cup_ne _ _ _ _ _ _ _ b _
  have card := @FieldBase.card_cup _ _ _ _ _ _ _ b _
  have : Nontrivial (Z (trivR k G)) := by
    rw [← h]
    exact Module.nontrivial_of_finrank_pos (R := k) (by rw [b.dim_Z]; omega)
  rw [h] at ne card
  obtain ⟨x,hx⟩ := exists_ne (0 : Z (trivR k G))
  obtain ⟨y,hy⟩ := ne hx
  obtain ⟨L,hL⟩ := Projective.exists_dual_ne_zero k hy
  refine ⟨L,fun z hz => ?_⟩
  let P := cup (trivR k G)
  have kill (w) (hw : L (P y w) ≠ 0) : P z w = 0 := by
    have wn : w ≠ 0 := by rintro rfl; exact hw (by simp)
    let f := P.flip w
    let l := L.comp f.range.subtype
    have ls : Surjective l := LinearMap.surjective_of_ne_zero fun e =>
      hw (show l (f.rangeRestrict y) = 0 by rw [e]; rfl)
    have : Finite f.range := (Nat.card_pos_iff.mp ((NeZero.pos p).trans_eq (card wn).symm)).2
    let := Fintype.ofFinite f.range
    have li : Injective l := (Finite.injective_iff_surjective_of_equiv
      (Fintype.equivOfCardEq (by
        rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_zmod]
        exact card wn))).mpr ls
    exact congrArg Subtype.val (show f.rangeRestrict z = 0 from li ((hz w).trans (map_zero l).symm))
  by_contra nz
  obtain ⟨w,hw⟩ := ne nz
  apply hw
  rw [cup_skew,neg_eq_zero]
  by_cases e : L (P y w) = 0
  · have a := kill (w+x) (by rw [map_add,map_add,e,zero_add]; exact hL)
    rwa [map_add,kill x hL,add_zero] at a
  · exact kill w e

end ECPoints.Local.FieldBase
