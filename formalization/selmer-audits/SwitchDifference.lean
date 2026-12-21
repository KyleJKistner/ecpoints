import PrimePowerSwitch

/-!
# From a marked derivative to a finite difference for prime-power switches

The only test rings needed for a degree-j array are iterated dual numbers
with j variables, one test per transversal. We expose the last variable
as the marked variable of Selmer.SwitchRing.frobenius_of_realization.
No simultaneous arithmetic existence of the marks is assumed here.
-/

set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch

open Selmer Selmer.SwitchRing Selmer.ProjectiveTables DualNumber TrivSqZeroExt
open scoped Selmer.Pairing

section Tests

variable {k : Type} [Field k] {X : Type*} [DecidableEq X] {s : Finset X}

/-- A finite local algebra with one labelled square-zero variable per position.
The functional top detects the product of all these variables. -/
structure Cube (k : Type) [Field k] (s : Finset X) where
  R : Type
  [ring : CommRing R]
  [starRing : StarRing R]
  [finite : Finite R]
  [alg : Algebra k R]
  π : R →ₐ[k] k
  nil : RingHom.ker π.toRingHom ^ (s.card+1) = ⊥
  fixed : ∀ a, star (algebraMap k R a) = algebraMap k R a
  x : X → R
  sq : ∀ i, x i ^ 2 = 0
  neg : ∀ i, star (x i) = -x i
  outside : ∀ i, i ∉ s → x i = 0
  top : R →+ k
  top_mono : ∀ (a : k) (J : Finset X),
    top (algebraMap k R a * ∏ i ∈ J, x i) = if J = s then a else 0

attribute [instance] Cube.ring Cube.starRing Cube.finite Cube.alg

namespace Cube

variable (A : Cube k s)

theorem units (a : A.R) (ha : A.π a ≠ 0) : IsUnit a := by
  let b := algebraMap k A.R (A.π a)⁻¹
  have h : 1 - a*b ∈ RingHom.ker A.π.toRingHom := by
    change A.π (1 - a*b) = 0
    rw [map_sub,map_one,map_mul,A.π.commutes,Algebra.id.map_eq_id, RingHom.id_apply,mul_inv_cancel₀ ha,sub_self]
  have hn := Ideal.pow_mem_pow h (s.card+1)
  rw [A.nil,Ideal.mem_bot] at hn
  have hu := IsNilpotent.isUnit_one_sub (show IsNilpotent (1-a*b) from ⟨_,hn⟩)
  rw [sub_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

instance finiteDim : FiniteDimensional k A.R := Module.Finite.of_finite

theorem unique (ρ : A.R →ₐ[k] k) : ρ = A.π := by
  ext x
  have h : x - algebraMap k A.R (A.π x) ∈ RingHom.ker A.π.toRingHom := by
    change A.π (x - algebraMap k A.R (A.π x)) = 0
    rw [map_sub,A.π.commutes,Algebra.id.map_eq_id,RingHom.id_apply,sub_self]
  have hn := Ideal.pow_mem_pow h (s.card+1)
  rw [A.nil,Ideal.mem_bot] at hn
  have he := congrArg ρ hn
  rw [map_pow,map_sub,ρ.commutes,Algebra.id.map_eq_id,RingHom.id_apply,map_zero] at he
  exact sub_eq_zero.mp (pow_eq_zero he)

theorem unit_for (ρ : A.R →ₐ[k] k) : ∀ a, ρ a ≠ 0 → IsUnit a := by
  rw [A.unique ρ]
  exact A.units

def empty (k : Type) [Field k] [StarRing k] [TrivialStar k] [Finite k] :
    Cube k (∅ : Finset X) where
  R := k
  π := AlgHom.id k k
  nil := by
    simp only [Finset.card_empty,zero_add,pow_one]
    apply bot_unique
    exact fun _ h => h
  fixed := fun _ => star_trivial _
  x := 0
  sq := fun _ => by simp
  neg := fun _ => by simp
  outside := fun _ _ => rfl
  top := AddMonoidHom.id k
  top_mono a J := by
    by_cases h : J = ∅
    · simp [h]
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
      rw [Finset.prod_eq_zero hi (show (0 : X → k) i = 0 from rfl), mul_zero,map_zero,if_neg h]

variable {i : X}

def jet (i : X) (j : X) : A.R[ε] := if j = i then ε else inl (A.x j)

theorem jet_prod (J : Finset X) (hi : i ∉ J) :
    (∏ j ∈ J, A.jet i j) = inlHom A.R A.R (∏ j ∈ J, A.x j) := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  exact if_neg (show j ≠ i from fun h => hi (h ▸ hj))

theorem jet_top (hi : i ∉ s) (a : k) (J : Finset X) :
    A.top ((algebraMap k A.R[ε] a * ∏ j ∈ J, A.jet i j).snd) =
      if J = insert i s then a else 0 := by
  by_cases h : i ∈ J
  · have he : J.erase i = s ↔ J = insert i s := by
      constructor
      · intro e
        rw [← e,Finset.insert_erase h]
      · intro e
        rw [e,Finset.erase_insert hi]
    conv_lhs => rw [← Finset.insert_erase h, Finset.prod_insert (Finset.not_mem_erase _ _),
      A.jet_prod _ (Finset.not_mem_erase _ _)]
    have e : A.jet i i = ε := if_pos rfl
    rw [e]
    change A.top ((inl (algebraMap k A.R a) * ((ε : A.R[ε]) * inl (∏ j ∈ J.erase i, A.x j))).snd) = _
    simpa only [DualNumber.snd_mul,fst_inl,snd_inl,snd_eps,fst_eps,zero_mul,one_mul,zero_add,add_zero,he] using A.top_mono a (J.erase i)
  · have ne : J ≠ insert i s := fun e => h (e.symm ▸ Finset.mem_insert_self _ _)
    rw [A.jet_prod J h,if_neg ne]
    change A.top ((inl (algebraMap k A.R a) * ((inl (∏ j ∈ J, A.x j)) : A.R[ε])).snd) = 0
    simp [DualNumber.snd_mul]

/-- Adjoin the last variable with the signed involution. -/
def push (hi : i ∉ s) : Cube k (insert i s) where
  R := A.R[ε]
  finite := JetRing.finite _
  π := { toRingHom := JetRing.residue A.π.toRingHom
         commutes' := JetRing.split_residue A.π.commutes }
  nil := by
    rw [Finset.card_insert_of_not_mem hi]
    exact JetRing.nilpotent A.nil
  fixed := fun a => by
    apply TrivSqZeroExt.ext
    · exact A.fixed a
    · exact (congrArg Neg.neg (star_zero A.R)).trans neg_zero
  x := A.jet i
  sq := fun j => by
    by_cases e : j = i
    · simp [jet,e,pow_two]
    · rw [jet, if_neg e,pow_two,inl_mul_inl,← pow_two, A.sq, inl_zero]
  neg := fun j => by
    by_cases e : j = i
    · simp [jet, e, Pairing.star_eps]
    · apply TrivSqZeroExt.ext <;> simp [jet, e,A.neg]
  outside := fun j hj => by
    simp only [Finset.mem_insert,not_or] at hj
    simp [jet,hj.1,A.outside j hj.2]
  top := A.top.comp (sndHom A.R A.R).toAddMonoidHom
  top_mono := A.jet_top hi

variable [Finite k] [StarRing k] [TrivialStar k]

theorem exists_cube (s : Finset X) : Nonempty (Cube k s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨empty k⟩
  | @insert i s hi ih =>
    obtain ⟨A⟩ := ih
    exact ⟨A.push hi⟩

end Cube
end Tests

section Probe
variable {k : Type} [Field k] {X O : Type*} [DecidableEq X] {J : Finset X}

/-- One finite prefix and one final direction. -/
structure Probe (k : Type) [Field k] (J : Finset X) where
  last : X
  mem : last ∈ J
  prior : Cube k (J.erase last)

namespace Probe

variable (P : Probe k J)

theorem available [Finite k] [StarRing k] [TrivialStar k] (h : J.Nonempty) :
    Nonempty (Probe k J) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨A⟩ := Cube.exists_cube (k := k) (J.erase i)
  exact ⟨⟨i,hi,A⟩⟩

def t : O ⊕ X → P.prior.R[ε] := Sum.elim (fun _ => 0) (P.prior.jet P.last)

theorem sq (i : O ⊕ X) : P.t i ^ 2 = 0 := by
  rcases i with (i|i)
  · exact zero_pow (by decide)
  · exact (P.prior.push (Finset.not_mem_erase _ _)).sq i

theorem neg (i : O ⊕ X) : star (P.t i) = -P.t i := by
  rcases i with (i|i)
  · exact (star_zero _).trans neg_zero.symm
  · exact (P.prior.push (Finset.not_mem_erase _ _)).neg i

theorem eps : P.t (Sum.inr (α := O) P.last) = ε := if_pos rfl

theorem other (i : O ⊕ X) (h : i ≠ Sum.inr P.last) : (P.t i).snd = 0 := by
  rcases i with (i|i)
  · rfl
  · have hn : i ≠ P.last := fun he => h (congrArg Sum.inr he)
    simp [t,Cube.jet,hn]

theorem nil : RingHom.ker P.prior.π.toRingHom ^ J.card = ⊥ := by
  have he : (J.erase P.last).card + 1 = J.card := Finset.card_erase_add_one P.mem
  exact he ▸ P.prior.nil

theorem hc {N : ℕ} (h : (N : k) = 0) : (N : P.prior.R[ε]) = 0 := by
  rw [← map_natCast (algebraMap k P.prior.R[ε]), h, map_zero]

def extract : P.prior.R[ε] →+ k := P.prior.top.comp (sndHom _ _).toAddMonoidHom

theorem extract_mono (a : k) (T : Finset X) :
    P.extract (algebraMap k P.prior.R[ε] a * ∏ j ∈ T, P.prior.jet P.last j) =
      if T = J then a else 0 := by
  have h := P.prior.jet_top (Finset.not_mem_erase _ _) a T
  rw [Finset.insert_erase P.mem] at h
  exact h

end Probe
end Probe

section Target
variable {k : Type} [Field k] {X : Type*} [DecidableEq X] {J : Finset X} (P : Probe k J)

namespace Probe

/-- Desired coefficient of the last variable. -/
def value (a : k) : P.prior.R :=
  algebraMap k P.prior.R a * ∏ j ∈ J.erase P.last, P.prior.x j

theorem top_value (a : k) : P.prior.top (P.value a) = a := by
  unfold value
  rw [P.prior.top_mono,if_pos rfl]

theorem high (a : k) :
    P.value a ∈ RingHom.ker P.prior.π.toRingHom ^ (J.erase P.last).card := by
  let I := RingHom.ker P.prior.π.toRingHom
  have hprod (S : Finset X) : (∏ j ∈ S, P.prior.x j) ∈ I ^ S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.card_insert_of_not_mem hi,pow_succ']
      apply Ideal.mul_mem_mul _ ih
      apply RingHom.mem_ker.mpr
      apply pow_eq_zero (n := 2)
      rw [← map_pow, P.prior.sq, map_zero]
  exact Ideal.mul_mem_left _ _ (hprod _)

end Probe
end Target

section Array

variable {K : Type*} [CommRing K] {O I H d : Type*} [Fintype O] [Fintype I] [Fintype H]
  [DecidableEq O] [DecidableEq I] [DecidableEq H] {N : ℕ} [NeZero N]

/-- Switches not belonging to the chosen array are indexed by O. -/
abbrev Positions (O I H : Type*) := O ⊕ (I × H)

def exponents (g : Switches (Positions O I H) N) (i : I) (h : H) : ℕ :=
  (g.toAdd (Sum.inr (i,h))).val

def extra (g : Switches (Positions O I H) N) (o : O) : ℕ := (g.toAdd (Sum.inl o)).val

def labels (outside : O → Bool) (e : Difference.Bits I H) (η : I → Bool) :
    Positions O I H → Bool :=
  Sum.elim outside (fun q => e q.1 (η q.1) q.2)

def coefs (Δ : Matrix d d (GroupRing K (Switches (Positions O I H) N)))
    (g : Switches (Positions O I H) N) : Matrix d d K :=
  Matrix.of (fun i j => coeff (Δ i j) g)

variable (π : K) {ζ : K} (root : ζ ^ N = 1) (hζ : ζ = 1+π)
  (outside : O → Bool) (e : Difference.Bits I H) (η : I → Bool)

include hζ in
omit [DecidableEq O] [DecidableEq I] [DecidableEq H] in
theorem character_bits (g : Switches (Positions O I H) N) :
    character root (bitVector N (labels outside e η)) g =
      (∏ q, ((1 + π) ^ (outside q).toNat) ^ extra g q) *
        Difference.term π (exponents g) e η := by
  have h (b : Bool) :
      ζ ^ (if b then (1 : Fin N) else 0).val = (1 + π) ^ b.toNat := by
    cases b
    · simp
    · rw [if_pos rfl, Fin.val_one', power_mod root,hζ]; rfl
  rw [character_product, Fintype.prod_sum_type, Fintype.prod_prod_type]
  unfold Difference.term Difference.row extra exponents bitVector labels
  simp only [Sum.elim_inl, Sum.elim_inr,h]

include hζ in
theorem specialized_bits (Δ : Matrix d d (GroupRing K (Switches (Positions O I H) N))) :
    Δ.map (specialize root (bitVector N (labels outside e η))) =
      Difference.matrixZ π (coefs Δ)
        (fun g => ∏ q, ((1+π) ^ (outside q).toNat) ^ extra g q) exponents e η := by
  ext i j
  rw [Matrix.map_apply]
  conv_lhs => rw [← expansion (Δ i j),map_sum]
  rw [Difference.matrixZ, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro g _
  rw [specialize,eval_term,character_bits π root hζ outside e η g,Matrix.smul_apply,smul_eq_mul]
  exact mul_comm _ _

variable {k : Type} [Field k] {J : Finset (I × H)} (P : Probe k J)
    (ρ : K →+* k) (hc : (N : k) = 0)

def reading :
    GroupRing K (Switches (Positions O I H) N) →+* P.prior.R[ε] :=
  readAt ((algebraMap k P.prior.R[ε]).comp ρ) P.t P.sq (P.hc hc)

theorem reading_term (g : Switches (Positions O I H) N) (a : K) :
    reading P ρ hc (term g a) =
      algebraMap k P.prior.R[ε] (ρ a) *
        ∏ i, ∏ h, (1 + P.prior.jet P.last (i,h)) ^ exponents g i h := by
  rw [reading,readAt,evalOver_term,prefix_apply,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [RingHom.comp_apply,Probe.t, Sum.elim_inl,Sum.elim_inr,smul_zero,add_zero,
    Finset.prod_const_one,one_mul,nsmul_eq_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro h _
  have sq : P.prior.jet P.last (i,h) * P.prior.jet P.last (i,h) = 0 := by
    rw [← pow_two]
    exact P.sq (Sum.inr (α := O) (i,h))
  rw [Difference.pow_square_zero sq]
  rfl

theorem extract_reading (x : GroupRing K (Switches (Positions O I H) N)) :
    P.extract (reading P ρ hc x) =
      Difference.squareCoeff (fun g => ρ (coeff x g)) exponents J := by
  conv_lhs => rw [← expansion x,map_sum]
  simp_rw [reading_term]
  have sq (i : I × H) : P.prior.jet P.last i * P.prior.jet P.last i = 0 := by
    rw [← pow_two]
    exact P.sq (Sum.inr (α := O) i)
  rw [Difference.square_expansion _ _ _ sq]
  simp_rw [← Difference.map_squareCoeff]
  rw [map_sum]
  simp only [P.extract_mono,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end Array

section Congruence

variable {K : Type*} [CommRing K] {O I H d : Type*} [Fintype O] [Fintype I] [Fintype H]
  [DecidableEq O] [DecidableEq I] [DecidableEq H] {N : ℕ} [NeZero N]
  {k : Type} [Field k] (ρ : K →+* k) (hc : (N : k) = 0)
  (Δ : Matrix d d (GroupRing K (Switches (Positions O I H) N))) (B : Matrix d d K)

/-- For every transversal c, it suffices to test one j-variable jet.
Only its highest coefficient matters. -/
def Prescribed : Prop :=
  ∀ c : I → H, ∃ P : Probe k (Difference.graph c),
    ∀ r s, P.extract (reading P ρ hc (Δ r s)) = Difference.prescribed (ρ (B r s)) c

/-- Exact marked readings suffice for the top-degree test. -/
theorem prescribed_of_deform
    (marks : ∀ c : I → H, ∃ P : Probe k (Difference.graph c),
      Δ.map (reading P ρ hc) =
        Pairing.deform 0 (B.map (fun a => P.value (Difference.prescribed (ρ a) c)))) :
    Prescribed ρ hc Δ B := by
  intro c
  obtain ⟨P,h⟩ := marks c
  refine ⟨P, fun r s => ?_⟩
  change P.prior.top ((Δ.map (reading P ρ hc) r s).snd) = _
  rw [h,Pairing.deform_snd,Matrix.map_apply,Probe.top_value]

variable (π : K) (ker : ∀ a, ρ a = 0 ↔ π ∣ a)

include ker in
theorem Prescribed.coefficient (h : Prescribed ρ hc Δ B) (r s : d) (c : I → H) :
    Difference.squareCoeff (fun g => Difference.residue π (coefs Δ g r s))
        exponents (Difference.graph c) =
      Difference.prescribed (Difference.residue π (B r s)) c := by
  obtain ⟨P,he⟩ := h c
  have h' := he r s
  rw [extract_reading] at h'
  rw [← Difference.map_squareCoeff, ← Difference.map_prescribed]
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton,← ker,map_sub, Difference.map_squareCoeff, Difference.map_prescribed]
  exact sub_eq_zero.mpr h'

variable {ζ : K} (root : ζ ^ N = 1) (hζ : ζ = 1+π)
  (outside : O → Bool) (e : Difference.Bits I H)

include ker hζ in
/-- Entrywise row-difference formula for actual specializations of one fixed
matrix. The outside bits and the number of unused switches are arbitrary. -/
theorem bitdiff_of_readings (h : Prescribed ρ hc Δ B) (r s : d) :
    π ^ (Fintype.card I + 1) ∣
      ((∑ η, Difference.sign K η •
          Δ.map (specialize root (bitVector N (labels outside e η)))) -
        π ^ Fintype.card I • ∑ t, (∏ i, Difference.gap K e i t) • B) r s := by
  simp_rw [specialized_bits π root hζ outside e _ Δ]
  rw [Matrix.sub_apply, Difference.matrix_alternating_entry, Difference.matrix_leading_entry]
  exact Difference.bit_difference_mod π _ _ exponents e _
    (fun g => Difference.outside_weight π (extra g) outside) (h.coefficient ρ hc Δ B π ker r s)

end Congruence

end ECPoints.PrimePowerSwitch
