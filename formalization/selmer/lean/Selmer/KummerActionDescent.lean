import Selmer.KummerActionOld

/-!
# Descent of values from the inertia-fixed field

In a finite decomposition group, if inertia is the full kernel on
residues then the inertia-fixed field has the same value group as the
decomposition-fixed field. The proof separates the residue actions on
inertia invariants by elementary symmetric functions. Linear independence
then gives a trace preserving each individual value. Neither the degree
formula for local fields nor a prime-to-wild assumption is used.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerAction
open Boundary Frobenius OldPrimes

section Symmetric
variable {I B K : Type*} [Fintype I] [CommRing B] [Field K]

private def coeff (f : I → B) (j : ℕ) : B :=
  ∑ s : Finset I, if s.card = j then ∏ i ∈ s, f i else 0

private theorem coeff_perm (f : I → B) (e : I ≃ I) (j : ℕ) :
    coeff (fun i => f (e i)) j = coeff f j := by
  unfold coeff
  refine Fintype.sum_equiv e.finsetCongr _ _ (fun s => ?_)
  simp only [Equiv.finsetCongr_apply,Finset.card_map,Finset.prod_map,Equiv.toEmbedding_apply]

private theorem coeff_map {C : Type*} [CommRing C] (φ : B →+* C) (f : I → B) (j : ℕ) :
    φ (coeff f j) = coeff (fun i => φ (f i)) j := by
  simp only [coeff,map_sum,apply_ite φ,map_zero,map_prod]

private theorem expand (f : I → K) (t : K) :
    (∏ i, (f i + t)) = ∑ j ∈ Finset.range (Fintype.card I + 1),
      coeff f j * t^(Fintype.card I - j) := by
  classical
  rw [Finset.prod_add,Finset.powerset_univ]
  simp only [coeff,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.range (Fintype.card I + 1))]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_const,Finset.card_sdiff (Finset.subset_univ s),Finset.card_univ]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,
    if_pos (Finset.mem_range_succ_iff.mpr (Finset.card_le_univ s))]

private theorem separate [Nonempty I] (f : I → B) (φ ψ : B →+* K) (x y : K)
    (hx : ∀ i, φ (f i) = x) (hy : ∀ i, ψ (f i) = y)
    (same : ∀ j, φ (coeff f j) = ψ (coeff f j)) : x = y := by
  have e : (∏ i, (φ (f i) + -y)) = ∏ i, (ψ (f i) + -y) := by
    rw [expand,expand]
    simp only [← coeff_map,same]
  by_contra h
  have nz : (∏ i, (φ (f i) + -y)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    rw [hx,← sub_eq_add_neg]; exact sub_ne_zero.mpr h
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact nz (e.trans (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hy,add_neg_cancel])))

end Symmetric

variable {k F Γ S : Type*} [Field k] [Field F] [Group Γ]
  {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S}
  {v : S} {q : ℕ} {C : Site D L A v q}

/-- The decomposition group preserves the integral ring and inertia
is the full kernel of its action on reductions. -/
structure Integral (C : Site D L A v q) where
  stable : ∀ g : A.D v, ∀ x : C.J.B, L (A.loc v g) (x : F) ∈ C.J.B
  kernel : ∀ g : A.D v, (∀ x y : C.J.B,
    L (A.loc v g) (x : F) = (y : F) → C.J.red y = C.J.red x) → g ∈ A.inertia v

namespace Integral
variable (H : Integral C)

def act (g : A.D v) : C.J.B →+* C.J.B where
  toFun x := ⟨_,H.stable g x⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_mul' x y := Subtype.ext (map_mul _ (x : F) (y : F))
  map_add' x y := Subtype.ext (map_add _ (x : F) (y : F))

theorem act_val (g : A.D v) (x : C.J.B) :
    ((H.act g x : C.J.B) : F) = L (A.loc v g) (x : F) := rfl

theorem act_mul (g h : A.D v) (x : C.J.B) : H.act (g*h) x = H.act g (H.act h x) := by
  apply Subtype.ext
  rw [H.act_val,H.act_val,H.act_val,map_mul,Roots.comp_apply]

theorem act_one (x : C.J.B) : H.act 1 x = x := by
  apply Subtype.ext
  rw [H.act_val,map_one,map_one]
  rfl

theorem inert (a : A.inertia v) (x : C.J.B) : C.J.red (H.act a x) = C.J.red x :=
  C.inertia a a.property _ _ rfl

theorem congr (g : A.D v) {x y : C.J.B} (h : C.J.red x = C.J.red y) :
    C.J.red (H.act g x) = C.J.red (H.act g y) := by
  obtain ⟨n,a,ha,rfl⟩ := C.gen g
  induction n with
  | zero =>
    rw [pow_zero,one_mul,H.inert ⟨a,ha⟩,H.inert ⟨a,ha⟩,h]
  | succ n ih =>
    have e (w : C.J.B) : C.J.red (H.act (A.fr v) w) = C.J.red w ^ q :=
      C.frobenius _ _ rfl
    rw [pow_succ',mul_assoc,H.act_mul,H.act_mul _ _ y,e,e,ih]

theorem mem (g : A.D v) (h : ∀ x, C.J.red (H.act g x) = C.J.red x) :
    g ∈ A.inertia v := by
  apply H.kernel
  intro x y hy
  have e : H.act g x = y := Subtype.ext hy
  rw [← e,h]

include H in
theorem normal : (A.inertia v).Normal := by
  constructor
  intro a ha g
  apply H.mem
  intro x
  rw [H.act_mul,H.act_mul]
  have e := H.congr g (H.inert ⟨a,ha⟩ (H.act g⁻¹ x))
  rw [← H.act_mul g g⁻¹,mul_inv_cancel,H.act_one] at e
  exact e


def fixed : Submonoid C.J.B where
  carrier := {x | ∀ a : A.inertia v, H.act a x = x}
  one_mem' := fun _ => map_one _
  mul_mem' {x y} hx hy a := by rw [map_mul,hx a,hy a]

theorem fixed_coeff [Fintype (A.inertia v)] (x : C.J.B) (j : ℕ) :
    coeff (fun a : A.inertia v => H.act a x) j ∈ H.fixed := by
  intro b
  rw [coeff_map]
  refine Eq.trans ?_ (coeff_perm (fun a : A.inertia v => H.act a x) (Equiv.mulLeft b) j)
  congr 1
  funext a
  exact (H.act_mul b a x).symm

def residue (g : A.D v) : H.fixed →* C.K :=
  (C.J.red.comp (H.act g)).toMonoidHom.comp H.fixed.subtype

theorem distinguish [Finite (A.inertia v)] (g h : A.D v) (he : H.residue g = H.residue h) :
    (g : A.D v ⧸ A.inertia v) = (h : A.D v ⧸ A.inertia v) := by
  classical
  letI := Fintype.ofFinite (A.inertia v)
  apply QuotientGroup.eq.mpr
  apply H.mem
  intro x
  have hs : C.J.red (H.act h x) = C.J.red (H.act g x) :=
    separate (fun a : A.inertia v => H.act a x)
      (C.J.red.comp (H.act h)) (C.J.red.comp (H.act g)) _ _
      (fun a => H.congr h (H.inert a x)) (fun a => H.congr g (H.inert a x))
      (fun j => DFunLike.congr_fun he.symm ⟨_,H.fixed_coeff x j⟩)
  have e := H.congr g⁻¹ hs
  rw [← H.act_mul,← H.act_mul,inv_mul_cancel,H.act_one] at e
  exact e

theorem injective [Finite (A.inertia v)] :
    Function.Injective (fun z : A.D v ⧸ A.inertia v => H.residue z.out) := by
  intro a b e
  exact (QuotientGroup.out_eq' a).symm.trans
    ((H.distinguish _ _ e).trans (QuotientGroup.out_eq' b))

/-- Linear independence over the residue field finds a weight for
which no cancellation occurs in the leading term of the trace. -/
theorem weight [Finite (A.inertia v)] [Fintype (A.D v ⧸ A.inertia v)]
    (c : (A.D v ⧸ A.inertia v) → C.K) (hc : ∀ z, c z ≠ 0) :
    ∃ t : H.fixed, (∑ z : A.D v ⧸ A.inertia v, c z * C.J.red (H.act z.out t)) ≠ 0 := by
  have li := (linearIndependent_monoidHom H.fixed C.K).comp _ H.injective
  by_contra! h
  apply hc (QuotientGroup.mk 1)
  apply (Fintype.linearIndependent_iff.mp li) c _ (QuotientGroup.mk 1)
  funext t
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact h t

include H in
theorem trace_fixed [Fintype (A.D v ⧸ A.inertia v)] (x : F)
    (hx : ∀ a ∈ A.inertia v, L (A.loc v a) x = x) (g : A.D v) :
    L (A.loc v g) (∑ z : A.D v ⧸ A.inertia v, L (A.loc v z.out) x) =
      ∑ z : A.D v ⧸ A.inertia v, L (A.loc v z.out) x := by
  letI := H.normal
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (g : A.D v ⧸ A.inertia v)) _ _ (fun z => ?_)
  let b : A.D v ⧸ A.inertia v := g * z
  have e : ((g * z.out : A.D v) : A.D v ⧸ A.inertia v) = (b.out : A.D v ⧸ A.inertia v) := by
    rw [QuotientGroup.mk_mul,QuotientGroup.out_eq',QuotientGroup.out_eq']
  have hi := hx _ (QuotientGroup.eq.mp e)
  have hz := congrArg (L (A.loc v (g * z.out))) hi
  rw [← Roots.comp_apply,← map_mul,mul_inv_cancel_left,map_mul,Roots.comp_apply] at hz
  exact hz.symm

end Integral

/-- Value data for a rational prime. Only on elements fixed by the
whole decomposition group is divisibility by ord(q) specified. -/
structure LocalValue (C : Site D L A v q) where
  ord : F → ℤ
  q_ne : (q : F) ≠ 0
  nonzero : ord (q : F) ≠ 0
  div : ∀ x y : F, x ≠ 0 → y ≠ 0 → ord (x/y) = ord x - ord y
  unit : ∀ x : F, x ≠ 0 → (ord x = 0 ↔ ∃ u : C.J.B, (u : F) = x ∧ C.J.red u ≠ 0)
  base : ∀ x : F, x ≠ 0 → (∀ g, L (A.loc v g) x = x) → ord (q : F) ∣ ord x

namespace LocalValue
variable (V : LocalValue C) (H : Integral C)

theorem one : V.ord 1 = 0 := by
  have e := V.div 1 1 one_ne_zero one_ne_zero
  rwa [div_one,sub_self] at e

theorem mul (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    V.ord (x*y) = V.ord x + V.ord y := by
  have e := V.div _ y (mul_ne_zero hx hy) hy
  rw [mul_div_cancel_right₀ _ hy] at e
  exact sub_eq_iff_eq_add.mp e.symm

theorem power (x : F) (hx : x ≠ 0) (m : ℤ) : V.ord (x^m) = m * V.ord x := by
  have p (n : ℕ) : V.ord (x^n) = (n : ℤ) * V.ord x := by
    induction n with
    | zero => rw [pow_zero,V.one,Nat.cast_zero,zero_mul]
    | succ n ih =>
      rw [pow_succ,V.mul _ _ (pow_ne_zero n hx) hx,ih,Nat.cast_succ,add_mul,one_mul]
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast,p]
  · rw [zpow_neg,zpow_natCast,← one_div,V.div _ _ one_ne_zero (pow_ne_zero n hx),
      V.one,p,zero_sub,neg_mul]

include H in
theorem preserves_zero (g : A.D v) (x : F) (hx : x ≠ 0) (hv : V.ord x = 0) :
    V.ord (L (A.loc v g) x) = 0 := by
  obtain ⟨u,rfl,hu⟩ := (V.unit x hx).mp hv
  apply (V.unit _ ((map_ne_zero _).mpr hx)).mpr
  refine ⟨H.act g u,rfl,fun e => hu ?_⟩
  have h := H.congr g⁻¹ (e.trans (map_zero C.J.red).symm)
  rwa [← H.act_mul,inv_mul_cancel,H.act_one,map_zero,map_zero] at h

include H in
/-- Preservation of units already implies preservation of all values,
by comparison with powers of the rational prime. -/
theorem preserves (g : A.D v) (x : F) (hx : x ≠ 0) :
    V.ord (L (A.loc v g) x) = V.ord x := by
  have nz := div_ne_zero (zpow_ne_zero (V.ord (q:F)) hx) (zpow_ne_zero (V.ord x) V.q_ne)
  have e := V.preserves_zero H g _ nz (by
    rw [V.div _ _ (zpow_ne_zero _ hx) (zpow_ne_zero _ V.q_ne),
      V.power _ hx,V.power _ V.q_ne,mul_comm,sub_self])
  have gx := (map_ne_zero (L (A.loc v g))).mpr hx
  rw [map_div₀,map_zpow₀,map_zpow₀,map_natCast,V.div _ _ (zpow_ne_zero _ gx)
    (zpow_ne_zero _ V.q_ne),V.power _ gx,V.power _ V.q_ne,mul_comm (V.ord x)] at e
  exact mul_left_cancel₀ V.nonzero (sub_eq_zero.mp e)

include H in
/-- For any inertia-fixed x, a suitable trace to the base has exactly
the same value. The decomposition group can have order divisible by
the residue characteristic. -/
theorem descent [Finite (A.D v)] (x : F) (hx : x ≠ 0)
    (hi : ∀ a ∈ A.inertia v, L (A.loc v a) x = x) :
    ∃ y : F, y ≠ 0 ∧ (∀ g, L (A.loc v g) y = y) ∧ V.ord y = V.ord x := by
  classical
  letI : Finite (A.D v ⧸ A.inertia v) := Finite.of_surjective _ QuotientGroup.mk_surjective
  letI := Fintype.ofFinite (A.D v ⧸ A.inertia v)
  have ratios (z : A.D v ⧸ A.inertia v) :
      ∃ u : C.J.B, (u : F) = L (A.loc v z.out) x / x ∧ C.J.red u ≠ 0 := by
    have h := (map_ne_zero (L (A.loc v z.out))).mpr hx
    apply (V.unit _ (div_ne_zero h hx)).mp
    rw [V.div _ _ h hx,V.preserves H _ x hx,sub_self]
  choose u hu hn using ratios
  obtain ⟨t,ht⟩ := H.weight (fun z => C.J.red (u z)) hn
  let s : C.J.B := ∑ z : A.D v ⧸ A.inertia v, u z * H.act z.out t
  have hs : C.J.red s ≠ 0 := by
    simp only [s,map_sum,map_mul]
    exact ht
  have ns : (s : F) ≠ 0 := by
    intro e
    have h : s = 0 := Subtype.ext e
    exact hs (by rw [h,map_zero])
  have hv : V.ord (s : F) = 0 := (V.unit _ ns).mpr ⟨s,rfl,hs⟩
  refine ⟨(s : F)*x,mul_ne_zero ns hx,?_,by rw [V.mul _ _ ns hx,hv,zero_add]⟩
  have e : (s : F) * x = ∑ z : A.D v ⧸ A.inertia v, L (A.loc v z.out) (x * (t.val : F)) := by
    change C.J.B.subtype s * x = _
    unfold s
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [Subring.subtype_apply,Subring.coe_mul,hu,H.act_val,map_mul,
      mul_right_comm,div_mul_cancel₀ _ hx]
  rw [e]
  apply H.trace_fixed
  intro a ha
  have h : H.act a t.val = t.val := t.property ⟨a,ha⟩
  rw [map_mul,hi a ha,← H.act_val,h]

def valuation [Finite (A.D v)] : Valuation C where
  ord := V.ord
  nonzero := V.nonzero
  div := V.div
  power := V.power
  unit x hx := (V.unit x hx).mp
  unram x hx hi := by
    obtain ⟨y,hy,hf,he⟩ := V.descent H x hx hi
    rw [← he]
    exact V.base y hy hf

end LocalValue
end Selmer.KummerAction

#print axioms Selmer.KummerAction.Integral.normal
#print axioms Selmer.KummerAction.Integral.distinguish
#print axioms Selmer.KummerAction.LocalValue.preserves
#print axioms Selmer.KummerAction.LocalValue.descent
#print axioms Selmer.KummerAction.LocalValue.valuation
