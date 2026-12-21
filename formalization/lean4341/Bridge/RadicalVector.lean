import Bridge.FullLevel
import Mathlib.Data.Nat.Factorization.Defs

/-!
# Simultaneous Kummer coordinates for rational primes

If x^m is a rational integer and x lies in an abelian extension,
x times its complex conjugate is rational. For odd m this forces every
exponent of x^m to be divisible by m, even at primes dividing m.
A finite character sum then proves surjectivity onto the full radical
vector group, for arbitrary odd m with μ_m in the base field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix IntermediateField Selmer
open scoped MatrixGroups Matrix
namespace ECPoints.Curve.Record.Kummer

section Abelian
variable {A : Type*} [CommGroup A] (χ : GQ →* A)

theorem commute_at {x : QB} (hx : x ∈ cut χ) (g h : GQ) :
    g (h x) = h (g x) := by
  have ht : (h*g)⁻¹ * (g*h) ∈ χ.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_comm (χ h),inv_mul_cancel]
  have hfix := (mem_fixedField_iff _ x).mp hx _ ht
  change (g*h) x = (h*g) x
  have he := congrArg (fun y => (h*g) y) hfix
  beta_reduce at he
  rw [← AlgEquiv.mul_apply, ← mul_assoc,mul_inv_cancel,one_mul] at he
  exact he

theorem conjugate_root {m : ℕ} (hm : m ≠ 0) {z : QB} (hz : z ^ m = 1) :
    conjInf z = z⁻¹ := by
  let _ : NeZero m := ⟨hm⟩
  obtain ⟨a,_,he⟩ := (primitive_zeta hm).eq_pow_of_pow_eq_one hz
  rw [← he,map_pow,zeta_conj,inv_pow]

theorem square_power {x : QB} {m r : ℕ} (hm : m ≠ 0)
    (hx : x ∈ cut χ) (hn : x ≠ 0) (hr : x ^ m = (r : QB)) :
    ∃ a : ℕ, a ^ m = r ^ 2 := by
  have hf (g : GQ) : g (x * conjInf x) = x * conjInf x := by
    let z := g x / x
    have hz : z ^ m = 1 := ratio_pow x hr hn g
    have hz' : z ≠ 0 := fun e => zero_ne_one (α := QB)
      ((zero_pow hm).symm.trans ((congrArg (· ^ m) e).symm.trans hz))
    have he : g x = z * x := (div_mul_cancel₀ _ hn).symm
    rw [map_mul,commute_at χ hx g conjInf,he,map_mul,conjugate_root hm hz]
    rw [mul_mul_mul_comm, mul_inv_cancel₀ hz', one_mul]
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed
    (k := ℚ) (x * conjInf x)).mpr hf
  have he : q^m = (r:ℚ)^2 := by
    apply (algebraMap ℚ QB).injective
    rw [map_pow,map_pow,map_natCast,hq,mul_pow,← map_pow,hr,map_natCast,pow_two]
  refine ⟨q.num.natAbs, ?_⟩
  rw [← Int.natAbs_pow,← Rat.num_pow,he,Rat.num_pow,Rat.num_natCast,
    Int.natAbs_pow,Int.natAbs_natCast]

theorem exponents_dvd {x : QB} {m r : ℕ} (hm : Odd m) (hx : x ∈ cut χ)
    (hn : x ≠ 0) (hr : x ^ m = (r : QB)) (q : ℕ) :
    m ∣ r.factorization q := by
  obtain ⟨a,ha⟩ := square_power χ (by obtain ⟨i,hi⟩ := hm; omega) hx hn hr
  have he := congrArg (fun z : ℕ => z.factorization q) ha
  beta_reduce at he
  rw [Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul] at he
  exact (Nat.coprime_two_right.mpr hm).dvd_of_dvd_mul_left ⟨_,he.symm⟩

end Abelian


section Characters
open scoped Classical

variable {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]
abbrev Labels (ι : Type*) (m : ℕ) := ι → rootsOfUnity m QB

def reading (w : Labels ι m) (u : ι → Fin m) : QB :=
  ∏ i, ((w i).val : QB) ^ (u i).val

theorem reading_zero (w : Labels ι m) : reading w 0 = 1 := by simp [reading]

omit [NeZero m] in
theorem reading_mul (x y : Labels ι m) (u : ι → Fin m) :
    reading (x*y) u = reading x u * reading y u := by
  simp only [reading,Pi.mul_apply,Subgroup.coe_mul, Units.val_mul,mul_pow,Finset.prod_mul_distrib]

omit [NeZero m] in
theorem sum_reading (x : Labels ι m) (hx : x ≠ 1) :
    ∑ u : ι → Fin m, reading x u = 0 := by
  have hi : ∃ i, x i ≠ 1 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := hi
  let z := ((x i).val : QB)
  have hz : z ^ m = 1 := congrArg Units.val (x i).property
  have hn : z ≠ 1 := fun e => hi (Subtype.ext (Units.ext e))
  unfold reading
  rw [← Fintype.prod_sum (fun i (j : Fin m) => ((x i).val : QB)^j.val)]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => z^j)]
  exact (mul_eq_zero.mp ((geom_sum_mul z m).trans (sub_eq_zero.mpr hz))).resolve_right
    (sub_ne_zero.mpr hn)

/-- A proper subgroup of the label group has a nontrivial annihilator.
No choices of primitive root or additive coordinates enter the proof. -/
theorem no_annihilator (H : Subgroup (Labels ι m))
    (h : ∀ u : ι → Fin m, (∀ y ∈ H, reading y u = 1) → u = 0) : H = ⊤ := by
  let _ := Fintype.ofFinite H
  apply top_unique
  intro x _
  by_contra hx
  have hn (y : H) : x * y.val ≠ 1 := by
    intro he
    exact hx ((H.mul_mem_cancel_right y.property).mp (he.symm ▸ H.one_mem))
  have zero : ∑ y : H, ∑ u : ι → Fin m, reading (x*y.val) u = 0 :=
    Finset.sum_eq_zero (fun y _ => sum_reading _ (hn y))
  have cancel (u : ι → Fin m) (hu : u ≠ 0) :
      ∑ y : H, reading (x*y.val) u = 0 := by
    have he : ∃ z : H, reading z.val u ≠ 1 := by
      by_contra! ht
      exact hu (h u (fun z hz => ht ⟨z,hz⟩))
    obtain ⟨z,hz⟩ := he
    have hi : (∑ y : H, reading (x*y.val) u) =
        (∑ y : H, reading (x*y.val) u) * reading z.val u := by
      rw [Finset.sum_mul]
      symm
      apply Fintype.sum_equiv (Equiv.mulRight z)
      intro y
      change _ = reading (x*(y.val * z.val)) u
      rw [← mul_assoc,reading_mul (x*y.val) z.val]
    exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,← hi,sub_self] :
      (∑ y : H, reading (x*y.val) u) * (reading z.val u - 1) = 0)).resolve_right
        (sub_ne_zero.mpr hz)
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun u _ hu => cancel u hu)
    (fun he => False.elim (he (Finset.mem_univ _)))] at zero
  simp only [reading_zero,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one] at zero
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne' zero

end Characters


section Vectors

variable {ι A : Type*} [CommGroup A] (χ : GQ →* A)
    {m : ℕ} [NeZero m] (v : ι → Nat.Primes) (x : ι → QB)
    (hm : ∀ y : QB, y ^ m = 1 → y ∈ cut χ)
    (hx : ∀ i, x i ^ m = ((v i).val : QB))

include hx in
theorem radical_nonzero (i : ι) : x i ≠ 0 := by
  intro h
  have he := hx i
  rw [h,zero_pow (NeZero.ne m)] at he
  exact Nat.cast_ne_zero.mpr (v i).property.ne_zero he.symm

def vector (hm : ∀ y : QB, y ^ m = 1 → y ∈ cut χ)
    (hx : ∀ i, x i ^ m = ((v i).val : QB)) :
    (cut χ).fixingSubgroup →* Labels ι m :=
  MonoidHom.pi fun i => rootChar (cut χ) (x i) hm (hx i) (radical_nonzero v x hx i)

variable [Fintype ι]

theorem reading_vector (u : ι → Fin m) (g : (cut χ).fixingSubgroup) :
    reading (vector χ v x hm hx g) u =
      g.val (∏ i, x i ^ (u i).val) / ∏ i, x i ^ (u i).val := by
  change ∏ i, (g.val (x i) / x i) ^ (u i).val = _
  simp only [map_prod,map_pow,div_pow,Finset.prod_div_distrib]

theorem product_factorization (hv : Function.Injective v) (u : ι → ℕ) (j : ι) :
    (∏ i, (v i).val ^ u i).factorization (v j).val = u j := by
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (v i).property.ne_zero),
    Finsupp.finsetSum_apply,Finset.sum_eq_single j]
  · rw [(v j).property.factorization_pow,Finsupp.single_eq_same]
  · intro i _ ne
    rw [(v i).property.factorization_pow,Finsupp.single_eq_of_ne]
    exact fun he => ne (hv (Subtype.ext he.symm))
  · exact fun h => False.elim (h (Finset.mem_univ _))

/-- Simultaneous surjectivity for distinct rational primes over an
abelian base containing μ_m, for every odd m. -/
theorem onto (ho : Odd m) (hv : Function.Injective v) :
    Function.Surjective (vector χ v x hm hx) := by
  apply MonoidHom.range_eq_top.mp
  apply no_annihilator
  intro u hu
  let y := ∏ i, x i ^ (u i).val
  let r := ∏ i, (v i).val ^ (u i).val
  have hn : y ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (radical_nonzero v x hx i))
  have hr : y ^ m = (r : QB) := by
    unfold y r
    rw [← Finset.prod_pow,Nat.cast_prod]
    exact Finset.prod_congr rfl (fun i _ => by rw [pow_right_comm,hx,Nat.cast_pow])
  have hy : y ∈ cut χ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (cut χ)]
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    have h := hu _ ⟨⟨g,hg⟩,rfl⟩
    rw [reading_vector] at h
    exact (div_eq_one_iff_eq hn).mp h
  funext i
  have hd := exponents_dvd χ ho hy hn hr (v i).val
  rw [show r.factorization (v i).val = _ from
    product_factorization v hv (fun j => (u j).val) i] at hd
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt hd (u i).isLt)

end Vectors


section Cyclotomic

variable (p : Nat.Primes) (n k : ℕ)

def labels (hk : k ≤ n+1) (B : Finset Nat.Primes) :
    BaseGal p n →* Labels B (p.val ^ k) :=
  vector (level p n) (fun i : B => i.val) (fun i => Mode.root p k i.val)
    (level_roots p n k hk) (fun i => Mode.root_pow p k i.val)

variable (hk : k ≤ n+1) (B : Finset Nat.Primes)

theorem labels_onto (hp : 3 ≤ p.val) :
    Function.Surjective (labels p n k hk B) :=
  onto _ _ _ _ _ ((p.property.odd_of_ne_two (by omega)).pow)
    (fun _ _ e => Subtype.ext e)

theorem labels_apply (g : BaseGal p n) (i : B) :
    ((labels p n k hk B g i).val : QB) =
      g.val (Mode.root p k i.val) / Mode.root p k i.val := rfl

theorem labels_mode (u : Nat.Primes → Fin (p.val ^ k)) (g : BaseGal p n) :
    reading (labels p n k hk B g) (fun i => u i.val) =
    Mode.value p k B (fun i => (u i).val) g.val := by
  simp only [reading,labels_apply,Mode.value]
  exact Finset.prod_attach B (fun i => (g.val (Mode.root p k i) / Mode.root p k i) ^ (u i).val)

end Cyclotomic


section Coordinates

variable (m : ℕ) [NeZero m]

theorem labels_card (ι : Type*) [Finite ι] :
    Nat.card (Labels ι m) = m ^ Nat.card ι :=
  (Nat.card_fun (α := ι) (β := rootsOfUnity m QB)).trans
    (congrArg (· ^ Nat.card ι) (primitive_zeta (NeZero.ne m)).card_rootsOfUnity)

def encode : Multiplicative (ZMod m) →* rootsOfUnity m QB where
  toFun a := by
    let z := zeta m ^ (a.toAdd).val
    have hz : z ^ m = 1 := by
      unfold z
      rw [pow_right_comm,(primitive_zeta (NeZero.ne m)).pow_eq_one,one_pow]
    have hn : z ≠ 0 := by
      intro e
      rw [e,zero_pow (NeZero.ne m)] at hz
      exact zero_ne_one hz
    exact ⟨Units.mk0 z hn, Units.ext (show z ^ m = 1 from hz)⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change zeta m ^ (0 : ZMod m).val = 1
    rw [ZMod.val_zero,pow_zero]
  map_mul' a b := Subtype.ext (Units.ext
    (root_add (primitive_zeta (NeZero.ne m)).pow_eq_one a.toAdd b.toAdd))

theorem encode_bijective : Function.Bijective (encode m) := by
  constructor
  · intro a b h
    exact congrArg Multiplicative.ofAdd
      (root_injective (primitive_zeta (NeZero.ne m)) (a₁ := a.toAdd) (a₂ := b.toAdd)
       (congrArg (fun z : rootsOfUnity m QB => (z.val : QB)) h))
  · intro z
    have hz : (z.val : QB)^m = 1 := congrArg Units.val z.property
    obtain ⟨i, hi, he⟩ := (primitive_zeta (NeZero.ne m)).eq_pow_of_pow_eq_one hz
    refine ⟨Multiplicative.ofAdd (i : ZMod m), Subtype.ext (Units.ext ?_)⟩
    change zeta m ^ (i : ZMod m).val = (z.val : QB)
    rw [ZMod.val_natCast_of_lt hi,he]

def coordinate : rootsOfUnity m QB ≃* Multiplicative (ZMod m) :=
  (MulEquiv.ofBijective (encode m) (encode_bijective m)).symm

theorem coordinate_eq (z : rootsOfUnity m QB) :
    zeta m ^ (coordinate m z).toAdd.val = (z.val : QB) :=
  congrArg (fun y : rootsOfUnity m QB => (y.val : QB))
    ((coordinate m).symm_apply_apply z)

end Coordinates

#print axioms square_power
#print axioms exponents_dvd
#print axioms no_annihilator
#print axioms onto
#print axioms labels_onto
#print axioms labels_mode
#print axioms labels_card
#print axioms coordinate_eq

end ECPoints.Curve.Record.Kummer
