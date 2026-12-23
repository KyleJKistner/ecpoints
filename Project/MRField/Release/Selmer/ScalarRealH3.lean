import MRField.Release.Selmer.ScalarRealH2
import MRField.Release.Selmer.ContinuousFibrePositive

/-!
# The continuous compact-support class in top degree

This file performs the calculation in degree three for the actual
modules of continuous cochains. The two arithmetic inputs to uniqueness
are global H³ vanishing and the normalization on local H². For the
isomorphism one also uses exactness at the sum of local H² and an
invariant-one family. These cohomological hypotheses are over the
field alone. All statements on the compact group extend to arbitrary
finite-dimensional commutative coefficient algebras.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ScalarRealization.Compact
open Boundary Primitive Filter RawFibre TraceExtension ContinuousFibre

variable {Γ S k R : Type*} [Group Γ] [Field k] [CommRing R]
    {N : Γ → Filter Γ} {A : Sites Γ S} {O : ∀ v, A.D v → Filter (A.D v)}

def d₃ (ξ : Γ →* R) : (Γ → Γ → Γ → R) →ₗ[R] (Γ → Γ → Γ → Γ → R) where
  toFun c g h i j := ξ g * c h i j - c (g*h) i j + c g (h*i) j - c g h (i*j) + c g h i
  map_add' c d := by
    funext g h i j
    simp only [Pi.add_apply,mul_add]
    abel
  map_smul' r c := by
    funext g h i j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_sub]
    rw [mul_left_comm]

theorem d₃_d₂ (ξ : Γ →* R) (a : Γ → Γ → R) : d₃ ξ (d₂ ξ a) = 0 := by
  funext g h i j
  simp only [d₃,LinearMap.coe_mk,AddHom.coe_mk,d₂,map_mul,mul_add,mul_sub,mul_assoc,
    Pi.zero_apply]
  abel

/-- Vanishing on the original global group and the prime-field module. -/
def Vanishing (χ : Γ →* k) (N : Γ → Filter Γ) : Prop :=
  ∀ c : Γ → Γ → Γ → k, LC₃ N c → d₃ χ c = 0 →
    ∃ a : Γ → Γ → k, LC₂ N a ∧ d₂ χ a = c

/-- Compact three-cycles have global cocycle and local primitive components. -/
def Z (A : Sites Γ S) (ξ : Γ →* R) (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) : Submodule R (A.Top R) where
  carrier := {z | LC₃ N z.1 ∧ (∀ v, LC₂ (O v) (z.2 v)) ∧ d₃ ξ z.1 = 0 ∧
    ∀ v g h i, d₂ (ξ.comp (A.loc v)) (z.2 v) g h i =
      z.1 (A.loc v g) (A.loc v h) (A.loc v i)}
  zero_mem' := ⟨(c3 R R N).zero_mem,fun v => (c2 R R (O v)).zero_mem,
    map_zero _,fun _ _ _ _ => by simp [d₂]⟩
  add_mem' := by
    rintro x y ⟨hx,ux,cx,ex⟩ ⟨hy,uy,cy,ey⟩
    refine ⟨(c3 R R N).add_mem hx hy,fun v => (c2 R R (O v)).add_mem (ux v) (uy v),?_,?_⟩
    · rw [Prod.fst_add,map_add,cx,cy,add_zero]
    · intro v g h i
      simp only [Prod.snd_add,Pi.add_apply,Prod.fst_add,← ex,← ey,d₂,mul_add]
      abel
  smul_mem' := by
    rintro r x ⟨hx,ux,cx,ex⟩
    refine ⟨(c3 R R N).smul_mem r hx,fun v => (c2 R R (O v)).smul_mem r (ux v),?_,?_⟩
    · rw [Prod.smul_fst,map_smul,cx,smul_zero]
    · intro v g h i
      simp only [Prod.smul_snd,Pi.smul_apply,Prod.smul_fst,← ex,d₂,smul_eq_mul,mul_add,mul_sub]
      rw [mul_left_comm]

/-- Genuine compact boundaries, using continuous primitives on both sides. -/
def B (A : Sites Γ S) (ξ : Γ →* R) (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) : Submodule R (A.Top R) where
  carrier := {z | ∃ a b, LC₂ N a ∧ (∀ v, LC₁ (O v) (b v)) ∧ cob A ξ a b = z}
  zero_mem' := by
    refine ⟨0,0,(c2 R R N).zero_mem,fun v => (c1 R R (O v)).zero_mem,?_⟩
    apply Prod.ext
    · funext g h i; simp [cob,Bar.s2,d₂]
    · funext v g h; simp [cob,Bar.s1,Sites.restrict₂]
  add_mem' := by
    rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
    refine ⟨a+c,b+d,(c2 R R N).add_mem ha hc,
      fun v => (c1 R R (O v)).add_mem (hb v) (hd v),?_⟩
    apply Prod.ext
    · funext g h i
      simp only [cob,Bar.s2,d₂,Prod.fst_add,Pi.add_apply,mul_add]
      abel
    · funext v g h
      simp only [cob,Bar.s1,Sites.restrict₂,Prod.snd_add,Pi.add_apply,Pi.sub_apply,mul_add]
      abel
  smul_mem' := by
    rintro r _ ⟨a,b,ha,hb,rfl⟩
    refine ⟨r • a,r • b,(c2 R R N).smul_mem r ha,
      fun v => (c1 R R (O v)).smul_mem r (hb v),?_⟩
    apply Prod.ext
    · funext g h i
      simp only [cob,Bar.s2,d₂,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,mul_add,mul_sub]
      rw [mul_left_comm]
    · funext v g h
      simp only [cob,Bar.s1,Sites.restrict₂,Prod.smul_snd,Pi.smul_apply,Pi.sub_apply,
        smul_eq_mul,mul_add,mul_sub]
      rw [mul_left_comm]

omit [CommRing R] in
private theorem loc_lc (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
    {a : Γ → Γ → R} (ha : LC₂ N a) (v : S) :
    LC₂ (O v) (A.restrict₂ a v) := by
  intro g h
  obtain ⟨P,hP,Q,hQ,e⟩ := ha (A.loc v g) (A.loc v h)
  exact ⟨A.loc v ⁻¹' P,cont v g hP,A.loc v ⁻¹' Q,cont v h hQ,
    fun x hx y hy => e (A.loc v x) hx (A.loc v y) hy⟩

private def scalar (ξ : Γ →* R) : Γ →* Module.End R R where
  toFun x := LinearMap.mulLeft R (ξ x)
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]

private theorem lc_scalar {ξ : Γ →* R} (h : LC₁ N ξ) : LC₁ N (scalar ξ) :=
  fun x => (h x).mono fun _ e => congrArg (LinearMap.mulLeft R) e

theorem boundaries_closed (ξ : Γ →* R) (mul : MulCont N) (lm : ∀ v, MulCont (O v))
    (lc : LC₁ N ξ) (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g))) :
    B A ξ N O ≤ Z A ξ N O := by
  rintro _ ⟨a,b,ha,hb,rfl⟩
  refine ⟨d2_lc mul (lc_scalar lc) ha,?_,d₃_d₂ ξ a,?_⟩
  · intro v
    have hl : LC₁ (O v) (ξ.comp (A.loc v)) :=
      fun g => (cont v g).eventually (lc (A.loc v g))
    exact (c2 R R (O v)).sub_mem (loc_lc cont ha v)
      (d1_lc (lm v) (lc_scalar hl) (hb v))
  · intro v g h i
    simp only [cob,d₂,Bar.s2,Bar.s1,Sites.restrict₂,MonoidHom.comp_apply,Pi.sub_apply,
      map_mul,mul_assoc,mul_add,mul_sub]
    abel

abbrev H3 (A : Sites Γ S) (ξ : Γ →* R) (N : Γ → Filter Γ)
    (O : ∀ v, A.D v → Filter (A.D v)) :=
  Z A ξ N O ⧸ (B A ξ N O).comap (Z A ξ N O).subtype

variable {χ : Γ →* k}

theorem reduce (van : Vanishing χ N)
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
    {z : A.Top k} (hz : z ∈ Z A χ N O) :
    ∃ w : ∀ v, cycles (χ.comp (A.loc v)) (O v),
      z - (0,fun v => (w v).val) ∈ B A χ N O := by
  obtain ⟨a,ha,ea⟩ := van z.1 hz.1 hz.2.2.1
  have lw (v : S) : z.2 v - A.restrict₂ a v ∈ cycles (χ.comp (A.loc v)) (O v) := by
    refine mem_cycles.mpr ⟨(c2 k k (O v)).sub_mem (hz.2.1 v) (loc_lc cont ha v),?_⟩
    change boundary₂ _ _ = _
    rw [map_sub,sub_eq_zero]
    funext g h i
    change d₂ _ _ g h i = d₂ _ _ g h i
    rw [hz.2.2.2,← ea]
    simp only [d₂,Sites.restrict₂,map_mul,MonoidHom.comp_apply]
  refine ⟨fun v => ⟨_,lw v⟩,a,0,ha,fun v => (c1 k k (O v)).zero_mem,?_⟩
  apply Prod.ext
  · simpa only [cob,Bar.s2,Prod.fst_sub,sub_zero] using ea
  · funext v g h
    simp only [cob,Prod.snd_sub,Pi.sub_apply,Bar.s1,Pi.zero_apply,mul_zero,sub_zero,add_zero]
    abel

section Algebra
variable [Algebra k R]

abbrev twist (R : Type*) [CommRing R] [Algebra k R] (χ : Γ →* k) :=
  (algebraMap k R).toMonoidHom.comp χ

omit [Field k] [Algebra k R] in
private theorem map_closed {D : Type*} [CommRing D] {ξ : Γ →* R} {η : Γ →* D}
    (f : R →+ D) (hf : ∀ g x, f (ξ g * x) = η g * f x)
    {z : A.Top R} (hz : z ∈ Z A ξ N O) : change A f z ∈ Z A η N O := by
  refine ⟨?_,?_,?_,?_⟩
  · intro g h i
    obtain ⟨P,hP,Q,hQ,U,hU,e⟩ := hz.1 g h i
    exact ⟨P,hP,Q,hQ,U,hU,fun x hx y hy t ht => congrArg f (e x hx y hy t ht)⟩
  · intro v g h
    obtain ⟨P,hP,Q,hQ,e⟩ := hz.2.1 v g h
    exact ⟨P,hP,Q,hQ,fun x hx y hy => congrArg f (e x hx y hy)⟩
  · funext g h i j
    have e := congrArg (fun t => f (t g h i j)) hz.2.2.1
    simpa only [change,d₃,LinearMap.coe_mk,AddHom.coe_mk,
      map_add,map_sub,hf,Pi.zero_apply,map_zero] using e
  · intro v g h i
    simpa only [change,d₂,MonoidHom.comp_apply,map_add,map_sub,hf] using
      congrArg f (hz.2.2.2 v g h i)

theorem read_closed (u : R →ₗ[k] k) {z : A.Top R} (hz : z ∈ Z A (twist R χ) N O) :
    change A u z ∈ Z A χ N O := by
  refine map_closed u.toAddMonoidHom ?_ hz
  intro g x
  change u (algebraMap k R (χ g) * x) = χ g * u x
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

theorem extend_closed {z : A.Top k} (hz : z ∈ Z A χ N O) :
    change A (algebraMap k R) z ∈ Z A (twist R χ) N O :=
  map_closed (algebraMap k R).toAddMonoidHom
    (fun g x => map_mul (algebraMap k R) (χ g) x) hz

theorem extend_boundary {z : A.Top k} (hz : z ∈ B A χ N O) :
    change A (algebraMap k R) z ∈ B A (twist R χ) N O := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hz
  refine ⟨fun g h => algebraMap k R (a g h), fun v g => algebraMap k R (b v g),?_,?_,?_⟩
  · intro g h
    obtain ⟨P,hP,Q,hQ,e⟩ := ha g h
    exact ⟨P,hP,Q,hQ,fun x hx y hy => congrArg (algebraMap k R) (e x hx y hy)⟩
  · exact fun v g => (hb v g).mono fun _ e => congrArg (algebraMap k R) e
  · apply Prod.ext
    · funext g h i
      simp [change,cob,Bar.s2,d₂,twist]
    · funext v g h
      simp [change,cob,Bar.s1,Sites.restrict₂,twist]

variable [FiniteDimensional k R]

theorem decompose (z : A.Top R) :
    z = ∑ i, (Module.finBasis k R) i •
      change A (algebraMap k R) (change A ((Module.finBasis k R).coord i) z) := by
  apply (pack A R).injective
  rw [map_sum,← expand (k := k) (pack A R z)]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,change_pack,change_pack]
  funext x
  simp only [simple,component,Algebra.smul_def,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm]
  rfl

omit [Field k] [Algebra k R] [FiniteDimensional k R] in
theorem zero_on_B {ξ : Γ →* R} {t : A.Top R →ₗ[R] R} (ht : Subcomplex.Descends A ξ t N O)
    {z : A.Top R} (hz : z ∈ B A ξ N O) : t z = 0 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hz
  exact ht a b ha hb

omit [FiniteDimensional k R] in
private theorem evaluate (van : Vanishing χ N)
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
    {t u : A.Top R →ₗ[R] R}
    (ht : Subcomplex.Descends A (twist R χ) t N O)
    (hu : Subcomplex.Descends A (twist R χ) u N O)
    (localEq : ∀ w : ∀ v, cycles (χ.comp (A.loc v)) (O v),
      t (change A (algebraMap k R) (0,fun v => (w v).val)) =
      u (change A (algebraMap k R) (0,fun v => (w v).val)))
    {z : A.Top k} (hz : z ∈ Z A χ N O) :
    t (change A (algebraMap k R) z) = u (change A (algebraMap k R) z) := by
  obtain ⟨w,hw⟩ := reduce van cont hz
  have hb := extend_boundary (R := R) hw
  have e (x y : A.Top k) : change A (algebraMap k R) (x-y) =
      change A (algebraMap k R) x - change A (algebraMap k R) y := by
    apply Prod.ext
    · funext g h i; simp [change]
    · funext v g h; simp [change]
  rw [e] at hb
  have et := zero_on_B ht hb
  have eu := zero_on_B hu hb
  rw [map_sub,sub_eq_zero] at et eu
  exact et.trans ((localEq w).trans eu.symm)

/-- Uniqueness on actual continuous compact cycles with R coefficients.
Only normalization on scalar local cocycles is tested. -/
theorem unique (van : Vanishing χ N)
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
    {t u : A.Top R →ₗ[R] R}
    (ht : Subcomplex.Descends A (twist R χ) t N O)
    (hu : Subcomplex.Descends A (twist R χ) u N O)
    (localEq : ∀ w : ∀ v, cycles (χ.comp (A.loc v)) (O v),
      t (change A (algebraMap k R) (0,fun v => (w v).val)) =
      u (change A (algebraMap k R) (0,fun v => (w v).val)))
    {z : A.Top R} (hz : z ∈ Z A (twist R χ) N O) : t z = u z := by
  rw [decompose (k := k) z,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,evaluate van cont ht hu localEq
    (read_closed ((Module.finBasis k R).coord i) hz)]

variable [Fintype S] (T : Data A χ N O)

theorem scalar_value (z : A.Top k) :
    T.trace R (change A (algebraMap k R) z) = algebraMap k R (T.base z) := by
  have e : (fun x : k => x • (1 : R)) = algebraMap k R := by
    funext x; rw [Algebra.smul_def,mul_one]
  have h := T.constant R 1 z
  rw [e,Algebra.smul_def,mul_one] at h
  exact h

theorem unique_trace (van : Vanishing χ N)
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
    {t : A.Top R →ₗ[R] R} (ht : Subcomplex.Descends A (twist R χ) t N O)
    (norm : ∀ w : ∀ v, cycles (χ.comp (A.loc v)) (O v),
      t (change A (algebraMap k R) (0,fun v => (w v).val)) =
        algebraMap k R (∑ v, T.inv v (w v).val))
    {z : A.Top R} (hz : z ∈ Z A (twist R χ) N O) : t z = T.trace R z := by
  refine unique van cont ht (T.descends R) (fun w => ?_) hz
  rw [norm,scalar_value,T.base_local]

end Algebra

section Exactness
variable [Fintype S] (H : Conditions χ N) (L : ∀ v, Conditions (χ.comp (A.loc v)) (O v))
    (cont : ∀ v g, Tendsto (A.loc v) (O v g) (N (A.loc v g)))
    (I : ∀ v, (L v).H2 →ₗ[k] k)
    (recip : ∀ a : H.H2, ∑ v, I v (res (A.loc v) H (L v) (cont v) a) = 0)

/-- Exactness at local scalar H², in the direction beyond reciprocity. -/
def Exact : Prop :=
  ∀ w : ∀ v, (L v).H2, ∑ v, I v (w v) = 0 →
    ∃ a : H.H2, ∀ v, res (A.loc v) H (L v) (cont v) a = w v

theorem local_boundary (ex : Exact H L cont I)
    (w : ∀ v, cycles (χ.comp (A.loc v)) (O v))
    (h : ∑ v, I v ((L v).cls (w v)) = 0) :
    ((0,fun v => (w v).val) : A.Top k) ∈ B A χ N O := by
  obtain ⟨x,hx⟩ := ex (fun v => (L v).cls (w v)) h
  obtain ⟨z,rfl⟩ := H.cls_surjective x
  have step (v : S) : ∃ b, LC₁ (O v) b ∧
      d₁ (χ.comp (A.loc v)) b = A.restrict₂ z.val v - (w v).val := by
    apply ((L v).cls_zero (pull (A.loc v) (cont v) χ z - w v)).mp
    rw [map_sub,sub_eq_zero,← res_cls (A.loc v) H (L v) (cont v)]
    exact hx v
  choose b hb eb using step
  refine ⟨z.val,b,(mem_cycles.mp z.property).1,hb,?_⟩
  apply Prod.ext
  · exact (mem_cycles.mp z.property).2
  · funext v
    change A.restrict₂ z.val v - d₁ (χ.comp (A.loc v)) (b v) = _
    rw [eb,sub_sub_cancel]

theorem scalar_kernel (van : Vanishing χ N) (ex : Exact H L cont I)
    {z : A.Top k} (hz : z ∈ Z A χ N O)
    (ht : (Data.ofLocal A H L cont I recip).base z = 0) : z ∈ B A χ N O := by
  obtain ⟨w,hw⟩ := reduce van cont hz
  have t := zero_on_B (Data.ofLocal A H L cont I recip).base_descends hw
  rw [map_sub,ht,zero_sub,neg_eq_zero,Data.base_local] at t
  have e : ∑ v, I v ((L v).cls (w v)) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) t
    intro v _
    exact (Data.ofLocal_inv A H L cont I recip v (w v)).symm
  simpa only [sub_add_cancel] using (B A χ N O).add_mem hw (local_boundary H L cont I ex w e)

variable (R : Type*) [CommRing R] [Algebra k R] [FiniteDimensional k R]

/-- For every finite-dimensional coefficient algebra, trace zero on a
compact cocycle is equivalent to being an actual continuous boundary. -/
theorem kernel (van : Vanishing χ N) (ex : Exact H L cont I)
    {z : A.Top R} (hz : z ∈ Z A (twist R χ) N O) :
    (Data.ofLocal A H L cont I recip).trace R z = 0 ↔ z ∈ B A (twist R χ) N O := by
  constructor
  · intro ht
    rw [decompose (k := k) z]
    refine (B A (twist R χ) N O).sum_mem fun i _ => (B A (twist R χ) N O).smul_mem _
      (extend_boundary (scalar_kernel H L cont I recip van ex
        (read_closed ((Module.finBasis k R).coord i) hz) ?_))
    rw [← Data.read,ht,map_zero]
  · exact zero_on_B ((Data.ofLocal A H L cont I recip).descends R)

/-- A unit local family over k gives a generator over every R. -/
theorem onto (unit : ∃ w : ∀ v, (L v).H2, ∑ v, I v (w v) = 1) :
    Function.Surjective (((Data.ofLocal A H L cont I recip).trace R).domRestrict
      (Z A (twist R χ) N O)) := by
  obtain ⟨w,hw⟩ := unit
  choose z hz using fun v => (L v).cls_surjective (w v)
  let y : A.Top k := (0,fun v => (z v).val)
  have hy : y ∈ Z A χ N O := by
    refine ⟨(c3 k k N).zero_mem,fun v => (mem_cycles.mp (z v).property).1,(by funext g h i j; simp [d₃,y]),?_⟩
    intro v g h i
    exact congrFun (congrFun (congrFun (mem_cycles.mp (z v).property).2 g) h) i
  have he : (Data.ofLocal A H L cont I recip).base y = 1 := by
    rw [show y = (0,fun v => (z v).val) from rfl,Data.base_local]
    refine Eq.trans (Finset.sum_congr rfl ?_) hw
    intro v _
    rw [Data.ofLocal_inv,hz]
  intro r
  refine ⟨r • ⟨_,extend_closed (R := R) hy⟩,?_⟩
  change (Data.ofLocal A H L cont I recip).trace R
    (r • change A (algebraMap k R) y) = _
  rw [map_smul,scalar_value,he,map_one,smul_eq_mul,mul_one]

/-- The normalized compact trace on cohomology is an isomorphism. -/
def equiv (van : Vanishing χ N) (ex : Exact H L cont I)
    (unit : ∃ w : ∀ v, (L v).H2, ∑ v, I v (w v) = 1) :
    H3 A (twist R χ) N O ≃ₗ[R] R :=
  let t := ((Data.ofLocal A H L cont I recip).trace R).domRestrict
    (Z A (twist R χ) N O)
  let e : (B A (twist R χ) N O).comap (Z A (twist R χ) N O).subtype = LinearMap.ker t :=
    Submodule.ext fun z => (kernel H L cont I recip R van ex z.property).symm
  (Submodule.quotEquivOfEq _ _ e).trans
    (t.quotKerEquivOfSurjective (onto H L cont I recip R unit))

theorem equiv_class (van : Vanishing χ N) (ex : Exact H L cont I)
    (unit : ∃ w : ∀ v, (L v).H2, ∑ v, I v (w v) = 1)
    (z : Z A (twist R χ) N O) :
    equiv H L cont I recip R van ex unit (Submodule.Quotient.mk z) =
      (Data.ofLocal A H L cont I recip).trace R z.val := rfl

end Exactness

#print axioms boundaries_closed
#print axioms unique_trace
#print axioms kernel
#print axioms equiv
#print axioms equiv_class

end Selmer.ScalarRealization.Compact
