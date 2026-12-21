import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Pi

/-!
# Integral assembly over a commutative group ring

Apply this with R = ℤₚ[Cₚ], C the sum of the base and cyclotomic
Selmer groups, Φ = (norm, difference), and j the sum of the two
embeddings. The common scalar q = norm + (σ - 1) acts as p on the
base and π on the cyclotomic part. Each branch ideal is generated
by the other operator. The exponents downstairs are n i + 1.

The arithmetic inputs are the two maps, their injectivity and
surjectivity, and a cyclic presentation DOWNSTAIRS. No splitting of
the middle module or independence of the lifts is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Assembly

open Module

variable {R S C D ι : Type*} [CommRing R]
  [AddCommGroup S] [Module R S] [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D] [Fintype ι]

/-- Order q^n on the branch R/I. -/
def thick (I : Ideal R) (q : R) (n : ℕ) : Ideal R := I ⊔ Ideal.span {q ^ n}

theorem mem_thick {I : Ideal R} {q r : R} {n : ℕ} :
    r ∈ thick I q n ↔ ∃ b : R, r - b * q ^ n ∈ I := by
  rw [thick, Submodule.mem_sup]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact ⟨b, by rw [mul_comm b, add_sub_cancel_right]; exact hx⟩
  · rintro ⟨b,hb⟩
    exact ⟨_,hb,b * q ^ n,Ideal.mem_span_singleton.mpr (dvd_mul_left _ _),
      sub_add_cancel _ _⟩

/-- The divisible summand D is retained. Only divisibility by q is used.
The last condition says that the branch ideal kills lifts of its generator. -/
structure Data (R S C D ι : Type*) [CommRing R]
    [AddCommGroup S] [Module R S] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] [Fintype ι] where
  Φ : S →ₗ[R] C
  j : C →ₗ[R] S
  q : R
  surj : Function.Surjective Φ
  inj : Function.Injective j
  scalar : ∀ s, j (Φ s) = q • s
  div : D →ₗ[R] C
  divisible : ∀ d : D, ∃ e : D, q • e = d
  gen : ι → C
  I : ι → Ideal R
  n : ι → ℕ
  span : ∀ c, ∃ (d : D) (a : ι → R), div d + ∑ i, a i • gen i = c
  rel : ∀ (d : D) (a : ι → R), div d + ∑ i, a i • gen i = 0 →
    d = 0 ∧ ∀ i, a i ∈ thick (I i) q (n i + 1)
  killed : ∀ i, q ^ (n i + 1) • gen i = 0
  live : ∀ i, q ^ n i • gen i ≠ 0
  branch : ∀ i y, Φ y = gen i → ∀ a ∈ I i, a • y = 0

namespace Data
variable (A : Data R S C D ι)

/-- No compatible choices of lifts are needed. -/
def y (i : ι) : S := (A.surj (A.gen i)).choose

@[simp] theorem Φ_y (i : ι) : A.Φ (A.y i) = A.gen i :=
  (A.surj (A.gen i)).choose_spec

theorem q_y (i : ι) : A.q • A.y i = A.j (A.gen i) := by
  rw [← A.scalar, A.Φ_y]

theorem Φ_j (c : C) : A.Φ (A.j c) = A.q • c := by
  apply A.inj
  rw [A.scalar, map_smul]

theorem pow_y (i : ι) (m : ℕ) :
    A.q ^ (m+1) • A.y i = A.j (A.q ^ m • A.gen i) := by
  rw [pow_succ, mul_smul, A.q_y, map_smul]

/-- Exact order in the q-filtration, one step beyond the given exponent. -/
theorem length_shift (i : ι) :
    A.q ^ (A.n i + 2) • A.y i = 0 ∧ A.q ^ (A.n i + 1) • A.y i ≠ 0 := by
  constructor
  · rw [A.pow_y i (A.n i + 1), A.killed, map_zero]
  · rw [A.pow_y]
    exact fun h => A.live i (A.inj (h.trans (map_zero A.j).symm))

def enlarged (i : ι) : Ideal R := thick (A.I i) A.q (A.n i + 2)

theorem enlarged_kills (i : ι) (r : R) (hr : r ∈ A.enlarged i) :
    r • A.y i = 0 := by
  obtain ⟨b,hb⟩ := mem_thick.mp hr
  have h := A.branch i (A.y i) (A.Φ_y i) _ hb
  rw [sub_smul, mul_smul, (A.length_shift i).1, smul_zero, sub_zero] at h
  exact h

/-- A relation downstairs makes each lifted term the image of
another multiple of the corresponding original generator. -/
theorem descend (i : ι) (a : R) (ha : a ∈ thick (A.I i) A.q (A.n i + 1)) :
    ∃ b : R, a - b * A.q ∈ A.I i ∧ a • A.y i = A.j (b • A.gen i) := by
  obtain ⟨t,ht⟩ := mem_thick.mp ha
  rw [pow_succ, ← mul_assoc] at ht
  refine ⟨t * A.q ^ A.n i,ht,?_⟩
  have h := A.branch i (A.y i) (A.Φ_y i) _ ht
  rw [sub_smul, mul_smul, A.q_y, ← map_smul] at h
  exact sub_eq_zero.mp h

def raw (d : D) (a : ι → R) := A.j (A.div d) + ∑ i, a i • A.y i

theorem Φ_raw (d : D) (a : ι → R) :
    A.Φ (A.raw d a) = A.div (A.q • d) + ∑ i, a i • A.gen i := by
  simp [raw,A.Φ_j,map_sum]

theorem raw_onto (c : C) : ∃ d a, A.Φ (A.raw d a) = c := by
  obtain ⟨d,a,hd⟩ := A.span c
  obtain ⟨e,he⟩ := A.divisible d
  exact ⟨e,a,by rw [A.Φ_raw, he, hd]⟩

/-- A relation after projection lands in the embedded module. -/
theorem raw_in_image (d : D) (a : ι → R) (hz : A.Φ (A.raw d a) = 0) :
    ∃ b : ι → R, (∀ i, a i - b i * A.q ∈ A.I i) ∧
      A.raw d a = A.j (A.div d + ∑ i, b i • A.gen i) := by
  rw [A.Φ_raw] at hz
  have h := (A.rel _ _ hz).2
  choose b hb hb' using fun i => A.descend i (a i) (h i)
  refine ⟨b,hb,?_⟩
  rw [raw,map_add,map_sum]
  exact congrArg (A.j (A.div d) + ·) (Finset.sum_congr rfl fun i _ => hb' i)

/-- The full kernel of the lifted presentation. This rules out
relations mixing the divisible block and the cyclic blocks. -/
theorem raw_zero_iff (d : D) (a : ι → R) :
    A.raw d a = 0 ↔ d = 0 ∧ ∀ i, a i ∈ A.enlarged i := by
  constructor
  · intro hz
    obtain ⟨b,hb,he⟩ := A.raw_in_image d a (by rw [hz, map_zero])
    rw [hz] at he
    have h := A.rel d b (A.inj (he.symm.trans (map_zero A.j).symm))
    refine ⟨h.1,fun i => ?_⟩
    obtain ⟨t,ht⟩ := mem_thick.mp (h.2 i)
    apply mem_thick.mpr
    refine ⟨t,?_⟩
    have hi := (A.I i).add_mem (hb i) ((A.I i).mul_mem_right A.q ht)
    rw [sub_mul, mul_assoc t, ← pow_succ, sub_add_sub_cancel] at hi
    exact hi
  · rintro ⟨rfl,ha⟩
    rw [raw, map_zero, map_zero, zero_add]
    exact Finset.sum_eq_zero (fun i _ => A.enlarged_kills i _ (ha i))

/-- The actual lifted cyclic modules, one quotient per index. -/
abbrev Blocks := (i : ι) → R ⧸ A.enlarged i

def project (a : ι → R) : A.Blocks := fun i => (A.enlarged i).mkQ (a i)

theorem project_onto : Function.Surjective A.project := by
  intro x
  choose a ha using fun i => (A.enlarged i).mkQ_surjective (x i)
  exact ⟨a,funext ha⟩

def block (i : ι) : R ⧸ A.enlarged i →ₗ[R] S :=
  (A.enlarged i).liftQ (LinearMap.toSpanSingleton R S (A.y i))
    (fun r hr => LinearMap.mem_ker.mpr (A.enlarged_kills i r hr))

@[simp] theorem block_project (i : ι) (a : ι → R) :
    A.block i (A.project a i) = a i • A.y i := rfl

def embed : D × A.Blocks →ₗ[R] S where
  toFun x := A.j (A.div x.1) + ∑ i, A.block i (x.2 i)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
    rw [add_add_add_comm]
  map_smul' a x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
      smul_add, Finset.smul_sum]

@[simp] theorem embed_project (d : D) (a : ι → R) :
    A.embed (d, A.project a) = A.raw d a := rfl

theorem embed_injective : Function.Injective A.embed := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨d,x⟩ h
  obtain ⟨a,rfl⟩ := A.project_onto x
  obtain ⟨hd,ha⟩ := (A.raw_zero_iff d a).mp h
  refine Prod.ext hd ?_
  funext i
  exact (Submodule.Quotient.mk_eq_zero (A.enlarged i)).mpr (ha i)

theorem embed_onto (c : C) : ∃ x, A.Φ (A.embed x) = c := by
  obtain ⟨d,a,h⟩ := A.raw_onto c
  exact ⟨(d,A.project a),h⟩

theorem image_le_embed : LinearMap.range A.j ≤ LinearMap.range A.embed := by
  rintro _ ⟨c,rfl⟩
  obtain ⟨x,hx⟩ := A.embed_onto c
  exact ⟨A.q • x,by rw [map_smul, ← A.scalar, hx]⟩

/-- Inside the kernel the lifted blocks occupy precisely the image of
the old q-torsion via j. -/
theorem intersection :
    LinearMap.range A.embed ⊓ LinearMap.ker A.Φ =
    LinearMap.range A.j ⊓ LinearMap.ker A.Φ := by
  apply le_antisymm _ (inf_le_inf_right _ A.image_le_embed)
  rintro _ ⟨⟨⟨d,x⟩,rfl⟩,hz⟩
  obtain ⟨a,rfl⟩ := A.project_onto x
  obtain ⟨b,_,h⟩ := A.raw_in_image d a hz
  exact ⟨⟨_,h.symm⟩,hz⟩

/-- The kernel upstairs is killed by q. -/
theorem kernel_q (s : S) : A.Φ s = 0 ↔ A.q • s = 0 := by
  rw [← A.scalar]
  exact ⟨fun h => by rw [h,map_zero], fun h => A.inj (h.trans (map_zero A.j).symm)⟩

/-- Downstairs q-torsion. -/
abbrev socle := LinearMap.ker (A.Φ.comp A.j)

theorem mem_socle (c : C) : c ∈ A.socle ↔ A.q • c = 0 := by
  rw [socle, LinearMap.mem_ker, LinearMap.comp_apply, A.Φ_j]

abbrev K := LinearMap.ker A.Φ

section Residue

variable (k : Type*) [Field k] [Algebra R k]
  [Module k A.K] [IsScalarTower R k A.K]
  [Module k A.socle] [IsScalarTower R k A.socle]

/-- The restriction of j to q-torsion, viewed over the residue field. -/
def residual (onto : Function.Surjective (algebraMap R k)) :
    A.socle →ₗ[k] A.K where
  toFun c := ⟨A.j c.val,c.property⟩
  map_add' c d := Subtype.ext (map_add A.j c.val d.val)
  map_smul' a c := by
    obtain ⟨r,rfl⟩ := onto a
    rw [RingHom.id_apply, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul]
    exact Subtype.ext (map_smul A.j r c.val)

variable (onto : Function.Surjective (algebraMap R k))

theorem residual_injective : Function.Injective (A.residual k onto) := by
  intro c d h
  exact Subtype.ext (A.inj (congrArg Subtype.val h))

theorem residual_range (x : A.K) :
    x ∈ LinearMap.range (A.residual k onto) ↔ x.val ∈ LinearMap.range A.embed := by
  constructor
  · rintro ⟨c,rfl⟩
    exact A.image_le_embed ⟨c.val,rfl⟩
  · intro hx
    have h : x.val ∈ LinearMap.range A.j ⊓ LinearMap.ker A.Φ := by
      rw [← A.intersection]
      exact ⟨hx,x.property⟩
    obtain ⟨c,hc⟩ := h.1
    have hs : c ∈ A.socle := by
      rw [socle, LinearMap.mem_ker, LinearMap.comp_apply,hc]
      exact x.property
    exact ⟨⟨c,hs⟩,Subtype.ext hc⟩

def extend (L : Submodule k A.K) : (D × A.Blocks) × L →ₗ[R] S :=
  A.embed.coprod (A.K.subtype.comp (L.subtype.restrictScalars R))

omit [Module k A.socle] [IsScalarTower R k A.socle] in
theorem extend_apply (L : Submodule k A.K) (x : D × A.Blocks) (y : L) :
    A.extend k L (x,y) = A.embed x + y.val.val := rfl

/-- Every complement of the old socle in the kernel completes the
lifted blocks to an R-linear direct sum. -/
theorem extend_bijective (L : Submodule k A.K)
    (hL : IsCompl (LinearMap.range (A.residual k onto)) L) :
    Function.Bijective (A.extend k L) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨x,y⟩ he
    rw [A.extend_apply] at he
    have hy : y.val ∈ LinearMap.range (A.residual k onto) := by
      rw [A.residual_range]
      exact ⟨-x,by rw [map_neg, neg_eq_iff_add_eq_zero]; exact he⟩
    have yz : y = 0 := Subtype.ext (Submodule.disjoint_def.mp hL.disjoint _ hy y.property)
    subst y
    have hx : A.embed x = 0 := by simpa using he
    exact Prod.ext (A.embed_injective (hx.trans (map_zero _).symm)) rfl
  · intro s
    obtain ⟨x,hx⟩ := A.embed_onto (A.Φ s)
    let t : A.K := ⟨s - A.embed x,LinearMap.mem_ker.mpr (by rw [map_sub,hx,sub_self])⟩
    have ht : t ∈ LinearMap.range (A.residual k onto) ⊔ L := by
      rw [hL.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨v,hv,w,hw,hvw⟩ := Submodule.mem_sup.mp ht
    obtain ⟨x',hx'⟩ := (A.residual_range k onto v).mp hv
    refine ⟨(x + x',⟨w,hw⟩),?_⟩
    rw [A.extend_apply,map_add,hx',add_assoc]
    have hh : v.val + w.val = s - A.embed x := congrArg Subtype.val hvw
    change A.embed x + (v.val + w.val) = s
    rw [hh, add_sub_cancel]

variable [FiniteDimensional k A.K]

theorem complement_dimension (L : Submodule k A.K)
    (hL : IsCompl (LinearMap.range (A.residual k onto)) L) :
    finrank k A.socle + finrank k L = finrank k A.K := by
  have he := Submodule.finrank_add_eq_of_isCompl hL
  rw [LinearMap.finrank_range_of_inj (A.residual_injective k onto)] at he
  exact he

include onto in
/-- In particular the leftover multiplicity is a genuine difference. -/
theorem socle_bound : finrank k A.socle ≤ finrank k A.K := by
  obtain ⟨L,hL⟩ := (LinearMap.range (A.residual k onto)).exists_isCompl
  exact (Nat.le_add_right _ _).trans_eq (A.complement_dimension k onto L hL)

/-- Integral assembly with the exact residual multiplicity. The branch
quotients have exponent parameter n i + 2 rather than n i + 1. -/
def assemble : ((D × A.Blocks) × (Fin (finrank k A.K - finrank k A.socle) → k)) ≃ₗ[R] S := by
  let ex := (LinearMap.range (A.residual k onto)).exists_isCompl
  let L := ex.choose
  have hL : IsCompl (LinearMap.range (A.residual k onto)) L := ex.choose_spec
  have hd : finrank k (Fin (finrank k A.K - finrank k A.socle) → k) = finrank k L := by
    rw [Module.finrank_pi, Fintype.card_fin, ← A.complement_dimension k onto L hL,
        Nat.add_sub_cancel_left]
  let e := (LinearEquiv.ofFinrankEq _ _ hd).restrictScalars R
  exact (LinearEquiv.prodCongr (LinearEquiv.refl R _) e).trans
    (LinearEquiv.ofBijective _ (A.extend_bijective k onto L hL))

include onto in
/-- Numerical version, keeping the module structure over R. -/
theorem assembly {b d : ℕ} (hb : finrank k A.K = b)
    (hd : finrank k A.socle = d) :
    d ≤ b ∧ Nonempty (((D × ((i : ι) → R ⧸ thick (A.I i) A.q (A.n i + 2))) ×
       (Fin (b - d) → k)) ≃ₗ[R] S) := by
  subst b
  subst d
  exact ⟨A.socle_bound k onto, ⟨A.assemble k onto⟩⟩

end Residue
end Data

section TwoOperators

/-- Abstract norm and difference identities. The projection is onto
the base factor of C. These identities suffice for the scalar and
branch hypotheses of Data. -/
structure Operators (R S C : Type*) [CommRing R]
    [AddCommGroup S] [Module R S] [AddCommGroup C] [Module R C] where
  Φ : S →ₗ[R] C
  j : C →ₗ[R] S
  base : C →ₗ[R] C
  N : R
  z : R
  norm : ∀ s, N • s = j (base (Φ s))
  diff : ∀ s, z • s = j (Φ s - base (Φ s))

namespace Operators
variable (P : Operators R S C)

theorem scalar (s : S) : P.j (P.Φ s) = (P.N + P.z) • s := by
  rw [add_smul,P.norm,P.diff,← map_add,add_sub_cancel]

/-- A lift of a pure generator is killed by the opposite branch
operator, without any adjustment of the lift. -/
theorem branch {c : C} {a : R}
    (pure : (P.base c = c ∧ a = P.z) ∨ (P.base c = 0 ∧ a = P.N))
    (s : S) (hs : P.Φ s = c) (r : R) (hr : r ∈ Ideal.span {a}) :
    r • s = 0 := by
  have h : a • s = 0 := by
    rcases pure with ⟨hc,rfl⟩ | ⟨hc,rfl⟩
    · rw [P.diff,hs,hc,sub_self,map_zero]
    · rw [P.norm,hs,hc,map_zero]
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hr
  rw [mul_comm, mul_smul, h, smul_zero]

/-- On z-invariants the norm acts as the scalar p. This identifies
the common kernel with the fixed p-torsion. -/
theorem kernel_iff (inj : Function.Injective P.j) (p : R)
    (fixed : ∀ s : S, P.z • s = 0 → P.N • s = p • s) (s : S) :
    P.Φ s = 0 ↔ P.z • s = 0 ∧ p • s = 0 := by
  constructor
  · intro h
    have hz : P.z • s = 0 := by rw [P.diff,h,map_zero,sub_self,map_zero]
    exact ⟨hz,by rw [← fixed s hz,P.norm,h,map_zero,map_zero]⟩
  · rintro ⟨hz,hp⟩
    apply inj
    rw [P.scalar,add_smul,hz,add_zero,fixed s hz,hp,map_zero]

end Operators
end TwoOperators

/-- Surjectivity modulo the embedded divisible block lifts to
surjectivity on the entire group. This does not assert arithmetic
duality on the reduced quotient. -/
theorem lift_surjectivity (Φ : S →ₗ[R] C) (j : C →ₗ[R] S) (q : R)
    (scalar : ∀ c, Φ (j c) = q • c) (div : D →ₗ[R] C)
    (divisible : ∀ d : D, ∃ e : D, q • e = d)
    (reduced : ∀ c : C, ∃ s d, Φ s + div d = c) : Function.Surjective Φ := by
  intro c
  obtain ⟨s,d,h⟩ := reduced c
  obtain ⟨e,he⟩ := divisible d
  exact ⟨s + j (div e),by rw [map_add,scalar,← map_smul,he,h]⟩

end Selmer.Assembly

#print axioms Selmer.Assembly.Operators.branch
#print axioms Selmer.Assembly.Operators.kernel_iff
#print axioms Selmer.Assembly.lift_surjectivity

#print axioms Selmer.Assembly.Data.length_shift
#print axioms Selmer.Assembly.Data.raw_zero_iff
#print axioms Selmer.Assembly.Data.embed_injective
#print axioms Selmer.Assembly.Data.intersection
#print axioms Selmer.Assembly.Data.extend_bijective
#print axioms Selmer.Assembly.Data.assembly

