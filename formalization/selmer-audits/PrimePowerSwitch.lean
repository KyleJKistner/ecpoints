import Selmer.FrameFamily
import Selmer.Difference
import Selmer.CycloBasis
import Selmer.FrameCharacter
import Selmer.SwitchAny
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Prime-power switches over a prime-characteristic residue field

This extension imports the supplied Selmer_Point_Model project. Its
specialization proofs adapt SwitchIntegral, BaselineFamily, TowerFamily,
FrameInput and FrameFamily. Its coefficient expansion adapts CycloBasis.
The residual prime p, switch order N = p^(a+1) and scalar modulus p^r are
kept separate. All arithmetic input hypotheses remain explicit.
-/

set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch

open Selmer Selmer.SwitchRing

section Ramification

variable {J : Type*} [CommRing J] [IsDomain J] {p a N : ℕ}

/-- Any two primitive N-th roots yield associated differences. -/
theorem associated_difference [NeZero N] {x y : J}
    (hx : IsPrimitiveRoot x N) (hy : IsPrimitiveRoot y N) :
    Associated (x - 1) (1 - y) := by
  have hd (u v : J) (hu : IsPrimitiveRoot u N) (hv : IsPrimitiveRoot v N) :
      u - 1 ∣ v - 1 := by
    obtain ⟨m, -, h⟩ := hu.eq_pow_of_pow_eq_one hv.pow_eq_one
    rw [← h]
    exact sub_one_dvd_pow_sub_one u m
  have h := associated_of_dvd_dvd (hd x y hx hy) (hd y x hy hx)
  simpa only [neg_sub] using h.neg_right

/-- Evaluation of Φ_N(1) gives the correct ramification index at every order. -/
theorem ramification (hp : Irreducible p) (hN : N = p^(a+1))
    {u : J} (hu : IsPrimitiveRoot u N) :
    Associated ((u - 1) ^ N.totient) (p : J) := by
  letI : Fact p.Prime := ⟨(Nat.irreducible_iff_nat_prime p).mp hp⟩
  have hpos : 0 < N := by rw [hN]; exact pow_pos (Nat.pos_of_ne_zero hp.ne_zero) _
  letI : NeZero N := ⟨hpos.ne'⟩
  have hprod := Associated.prod (primitiveRoots N J) (fun _ => u - 1) (fun y => 1 - y)
    (fun y hy => associated_difference hu ((mem_primitiveRoots hpos).mp hy))
  have hev : Polynomial.eval 1 (Polynomial.cyclotomic N J) = (p : J) := by
    rw [hN, Polynomial.eval_one_cyclotomic_prime_pow]
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hu, Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
  rwa [Finset.prod_const, hu.card_primitiveRoots, hev] at hprod

end Ramification

section Coefficients

variable {J k : Type*} [CommRing J] [StarRing J] [Field k] {p a N : ℕ}
    (C : Cyclo.Data J k N) (hp : Irreducible p) (hN : N = p^(a+1))

include C hN in
theorem char_p : (p : k) = 0 := by
  have h := C.char
  rw [hN, Nat.cast_pow] at h
  exact pow_eq_zero h

include C hp hN in
theorem digits_surjective [Finite k] (size : Nat.card k = p) :
    Function.Surjective (Int.cast : ℤ → k) := by
  have bound : Nat.card k ≤ Nat.card (Fin p) := by
    rw [size, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro x
  obtain ⟨i, hi⟩ := ((Cyclo.cast_injective hp (char_p C hN)).bijective_of_nat_card_le bound).2 x
  exact ⟨i.val, by rw [Int.cast_natCast]; exact hi⟩

variable [IsDomain J] (primitive : IsPrimitiveRoot C.u N)

include hp hN primitive in
theorem ramification_power (r : ℕ) : Associated (C.π ^ (N.totient*r)) ((p : J) ^ r) := by
  rw [pow_mul]
  exact (ramification hp hN primitive).pow_pow

include hp hN primitive in
theorem ker_p (r : ℕ) (x : J) : C.fJ (N.totient*r) x = 0 ↔ (p : J)^r ∣ x := by
  rw [C.ker, (ramification_power C hp hN primitive r).dvd_iff_dvd_left]

include hp hN primitive in
theorem p_power_zero_iff (m r : ℕ) : (p : C.R m)^r = 0 ↔ m ≤ N.totient*r := by
  rw [← map_natCast (C.fJ m), ← map_pow, C.ker,
    ← (ramification_power C hp hN primitive r).dvd_iff_dvd_right, C.power_dvd]

include hp hN primitive in
theorem prime_dvd_cast (r n : ℕ) : (p : J) ^ r ∣ (n : J) ↔ p ^ r ∣ n := by
  have hc := char_p C hN
  have hne : (p : J) ≠ 0 := by
    intro h
    have hd := (ramification hp hN primitive).dvd'
    rw [h, zero_dvd_iff] at hd
    exact C.nonzero _ hd
  constructor
  · induction r generalizing n with
    | zero => rw [pow_zero]; exact fun _ => one_dvd _
    | succ r ih =>
      rintro ⟨b, hb⟩
      rw [pow_succ', mul_assoc] at hb
      have h : p ∣ n := (Cyclo.cast_zero_iff hp hc n).mp (by
        rw [← map_natCast C.ρ, hb, map_mul, map_natCast, hc, zero_mul])
      obtain ⟨c, rfl⟩ := h
      rw [Nat.cast_mul] at hb
      obtain ⟨d, hd⟩ := ih c ⟨b, mul_left_cancel₀ hne hb⟩
      exact ⟨d, by rw [pow_succ', mul_assoc, hd]⟩
  · rintro ⟨b, rfl⟩
    rw [Nat.cast_mul, Nat.cast_pow]
    exact dvd_mul_right _ _

include hp hN primitive in
theorem scalar_zero (r n : ℕ) : (n : C.R (N.totient*r)) = 0 ↔ p^r ∣ n := by
  rw [← map_natCast (C.fJ (N.totient*r)), ker_p C hp hN primitive,
    prime_dvd_cast C hp hN primitive]

/-- The scalar source has prime-power order p^r, independently of N. -/
def scalarAt (r : ℕ) : ZMod (p^r) →+* C.R (N.totient*r) :=
  Cyclo.castMod (Nat.pow_pos (Nat.pos_of_ne_zero hp.ne_zero))
    ((scalar_zero C hp hN primitive r _).mpr dvd_rfl)

theorem scalar_injective (r : ℕ) : Function.Injective (scalarAt C hp hN primitive r) :=
  Cyclo.castMod_injective _ _ (fun n => (scalar_zero C hp hN primitive r n).mp)

include hp hN primitive in
/-- A p^j-th power changes the uniformizer distance to p^j. -/
theorem power_distance (j : ℕ) (hj : j ≤ a) :
    Associated (C.u ^ (p^j) - 1) (C.π ^ (p^j)) := by
  have hpp := (Nat.irreducible_iff_nat_prime p).mp hp
  have hpos : 0 < N := hN ▸ pow_pos hpp.pos _
  let d := p ^ ((a - j) + 1)
  have hd : 0 < d := pow_pos hpp.pos _
  have hmul : N = p^j * d := by
    rw [hN]
    unfold d
    rw [← pow_add, show j + (a - j + 1) = a + 1 by omega]
  have hprim : IsPrimitiveRoot (C.u ^ (p^j)) d := primitive.pow hpos hmul
  have hne : C.u ^ (p^j) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro he
    have hle := Nat.le_of_dvd (pow_pos hpp.pos j) (primitive.dvd_of_pow_eq_one _ he)
    rw [hN] at hle
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hpp.one_lt (by omega))) hle
  have ht : N.totient = p^j * d.totient := by
    rw [hN]
    unfold d
    rw [Nat.totient_prime_pow_succ hpp, Nat.totient_prime_pow_succ hpp,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le hj]
  have hassoc := (ramification hp (show d = p^((a-j)+1) from rfl) hprim).trans
    (ramification hp hN primitive).symm
  obtain ⟨s, u, h⟩ := C.uniformizer.factor _ hne
  have hassoc' : Associated (C.π ^ s) (C.u ^ (p^j) - 1) := by
    rw [h]
    exact (associated_mul_unit_left _ _ u.isUnit).symm
  have hpow : Associated (C.π ^ (s*d.totient)) (C.π ^ N.totient) := by
    rw [pow_mul]
    exact hassoc'.pow_pow.trans hassoc
  have he : s*d.totient = N.totient := le_antisymm
    ((C.power_dvd _ _).mp hpow.dvd) ((C.power_dvd _ _).mp hpow.dvd')
  have hs := Nat.mul_right_cancel (Nat.totient_pos.mpr hd) (he.trans ht)
  simpa only [hs] using hassoc'.symm

include hp hN primitive in
theorem power_eq_one (j m : ℕ) (hj : j ≤ a) :
    C.fJ m C.u ^ (p^j) = 1 ↔ m ≤ p^j := by
  rw [← map_pow, ← map_one (C.fJ m), C.eq,
    (power_distance C hp hN primitive j hj).dvd_iff_dvd_right, C.power_dvd]

include hp hN primitive in
/-- Sharp precision threshold, unlike the prime-order threshold m ≥ 2. -/
theorem primitive_iff (m : ℕ) : IsPrimitiveRoot (C.fJ m C.u) N ↔ p^a < m := by
  have hpp := (Nat.irreducible_iff_nat_prime p).mp hp
  have hroot := C.reduced_root m
  constructor
  · intro h
    by_contra! hle
    have hdiv := h.dvd_of_pow_eq_one _ ((power_eq_one C hp hN primitive a m le_rfl).mpr hle)
    have hle' := Nat.le_of_dvd (pow_pos hpp.pos a) hdiv
    rw [hN] at hle'
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right hpp.one_lt (Nat.lt_succ_self _))) hle'
  · intro hm
    have hdiv := (orderOf_dvd_of_pow_eq_one hroot).trans (dvd_of_eq hN)
    rw [Nat.dvd_prime_pow hpp] at hdiv
    obtain ⟨j, hj, he⟩ := hdiv
    have hja : j = a + 1 := by
      by_contra hne
      have hj' : j ≤ a := by omega
      have hle := (power_eq_one C hp hN primitive j m hj').mp
        (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq he))
      exact (Nat.not_le_of_lt hm) (hle.trans (Nat.pow_le_pow_right hpp.pos hj'))
    have horder : N = orderOf (C.fJ m C.u) := hN.trans (by rw [he, hja])
    exact Eq.mp (congrArg (IsPrimitiveRoot (C.fJ m C.u)) horder.symm)
      (IsPrimitiveRoot.orderOf (C.fJ m C.u))

include hp hN primitive in
theorem specialization_injective [NeZero N] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (hm : p^a < m) :
    Function.Injective (specialize (ι := ι) (C.reduced_root m)) := by
  intro x y h
  funext i
  apply Fin.ext
  apply ((primitive_iff C hp hN primitive m).mpr hm).pow_inj (x i).isLt (y i).isLt
  exact (specialize_generator _ x i).symm.trans
    ((DFunLike.congr_fun h (generator _ N i)).trans (specialize_generator _ y i))

include hp hN in
omit [IsDomain J] in
theorem precision_gt (large : 2 < p) {r : ℕ} (hr : 0 < r) : p^a < N.totient*r := by
  have hpp := (Nat.irreducible_iff_nat_prime p).mp hp
  rw [hN, Nat.totient_prime_pow_succ hpp, mul_assoc]
  have h : 1 < (p - 1)*r := by
    have h' := Nat.mul_le_mul_left (p-1) hr
    omega
  simpa using Nat.mul_lt_mul_of_pos_left h (pow_pos hpp.pos a)

end Coefficients

section Basis

variable {J k : Type*} [CommRing J] [StarRing J] [Field k] {p a N : ℕ}
  (A : Cyclo.Data J k N) (hp : Irreducible p) (hN : N = p^(a+1))
  [IsDomain J] (primitive : IsPrimitiveRoot A.u N) [Finite k] (size : Nat.card k = p)

include hp hN size in
omit [IsDomain J] in
theorem expand_pi (d : ℕ) (x : J) :
    ∃ (v : Fin d → ℤ) (y : J), x = (∑ i, (v i : J) * A.π ^ i.val) + A.π ^ d * y := by
  induction d generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ d ih =>
    obtain ⟨a,z,rfl⟩ := A.digits (digits_surjective A hp hN size) x
    obtain ⟨v,y,rfl⟩ := ih z
    refine ⟨Fin.cons a v,y,?_⟩
    rw [Fin.sum_univ_succ,Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,
      pow_succ' A.π d,mul_add,Finset.mul_sum,← add_assoc,← mul_assoc]
    apply congrArg (· + _)
    apply congrArg (a + · : J → J)
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.cons_succ,Fin.val_succ,pow_succ']
    ring

include hp hN primitive size in
theorem expand_p (n : ℕ) (x : J) :
    ∃ (v : Fin N.totient → ℤ) (y : J), x = (∑ i, (v i : J) * A.π ^ i.val) + (p : J) ^ n * y := by
  induction n generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ n ih =>
    obtain ⟨v,z,rfl⟩ := expand_pi A hp hN size N.totient x
    obtain ⟨c,hc⟩ := (ramification hp hN primitive).dvd'
    obtain ⟨u,y,hu⟩ := ih (c * z)
    refine ⟨fun i => v i + p * u i,y,?_⟩
    rw [hc,mul_assoc,hu,mul_add,Finset.mul_sum,← add_assoc,← Finset.sum_add_distrib,pow_succ',
      ← mul_assoc]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro i _
    rw [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

/-- The coordinate map for 1, π, ..., π^(φ(N)−1). -/
def encode (n : ℕ) (v : Fin N.totient → ZMod (p ^ n)) : A.R (N.totient*n) :=
  ∑ i, scalarAt A hp hN primitive n (v i) * A.fJ (N.totient*n) A.π ^ i.val

include size in
theorem encode_onto (n : ℕ) : Function.Surjective (encode A hp hN primitive n) := by
  intro x
  obtain ⟨z,rfl⟩ := A.onto _ x
  obtain ⟨v,y,rfl⟩ := expand_p A hp hN primitive size n z
  refine ⟨fun i => (v i : ZMod (p ^ n)),?_⟩
  rw [map_add, (ker_p A hp hN primitive n _).mpr (dvd_mul_right _ _),add_zero,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_intCast,map_mul,map_intCast,map_pow]

include size in
theorem encode_bijective (n : ℕ) : Function.Bijective (encode A hp hN primitive n) := by
  letI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  apply (encode_onto A hp hN primitive size n).bijective_of_nat_card_le
  rw [Nat.card_fun,A.card,size,Nat.card_eq_fintype_card (α := ZMod (p ^ n)), ZMod.card,
    Nat.card_eq_fintype_card (α := Fin N.totient),Fintype.card_fin,← pow_mul,Nat.mul_comm]

def coordinates (n : ℕ) :
    letI : Module (ZMod (p ^ n)) (A.R (N.totient*n)) := Module.compHom _ (scalarAt A hp hN primitive n)
    (Fin N.totient → ZMod (p ^ n)) ≃ₗ[ZMod (p ^ n)] A.R (N.totient*n) := by
  letI : Module (ZMod (p ^ n)) (A.R (N.totient*n)) := Module.compHom _ (scalarAt A hp hN primitive n)
  let f : (Fin N.totient → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] A.R (N.totient*n) :=
    { toFun := encode A hp hN primitive n
      map_add' := fun x y => by
        simp only [encode,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      map_smul' := fun c x => by
        change encode A hp hN primitive n (c • x) = scalarAt A hp hN primitive n c * encode A hp hN primitive n x
        simp only [encode,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc] }
  exact LinearEquiv.ofBijective f (encode_bijective A hp hN primitive size n)

end Basis


section Switches

variable {p a N : ℕ} [NeZero N] {ι : Type*}

/-- The exponent is the full switch order. The p-group test uses the residual prime. -/
theorem switches_primary (hN : N = p^(a+1)) (g : Switches ι N) :
    ∃ e : ℕ, g ^ (p^e) = 1 :=
  ⟨a+1, (congrArg (fun n : ℕ => g ^ n) hN.symm).trans (switches_pow g)⟩

variable {R k : Type*} [CommRing R] [Field k] [Fintype ι] [DecidableEq ι]
    {ρ : R →+* k} (hp : Irreducible p) (hN : N = p^(a+1)) (hc : (p : k) = 0)

include hp hN hc in
theorem specialize_residue {ζ : R} (root : ζ ^ N = 1) (e : ι → Fin N) :
    ρ.comp (specialize root e) = residue (Switches ι N) ρ :=
  eval_comp hp (switches_primary hN) hc _

include hp hN hc in
theorem switches_nil [Finite R] (surj : Function.Surjective ρ)
    {m : ℕ} (nil : RingHom.ker ρ ^ m = ⊥) :
    RingHom.ker (residue (Switches ι N) ρ) ^ Nat.card (GroupRing R (Switches ι N)) = ⊥ :=
  nilpotent hp (switches_primary hN) hc surj nil

end Switches

section ChosenFamily
open Boundary ContinuousFibre ResidualRows Normalize Duality Matrix

variable {R k Γ S W I ι d J Y Λ Z : Type*}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [Group Γ] [Fintype S] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  [CommRing J] [StarRing J] [AddCommGroup Y] [Module J Y] [Group Λ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p exp nS : ℕ} [NeZero nS] {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι nS}
  {F : Diagram A (universal a ν) N O} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches ι nS)) (I → GroupRing R (Switches ι nS))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches ι nS)}
  {χ₀ : Γ →* k} {redV : (I → GroupRing R (Switches ι nS)) →+ W}
  {n : ℕ} {ω : Γ →* ZMod n} {hn : 0 < n}
  {T : MixedTrace.Data A ω N O} {φ : ZMod n →+* GroupRing R (Switches ι nS)}
  {red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀}
  {charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ χ₀ F G}
  {π : J} {fJ : J →+* R}
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ} {ζ : R}

set_option maxHeartbeats 2200000 in
/-- This form asks for local data only for the chosen vectors. -/
theorem chosen_integral {Ω : Type*} (label : Ω → ι → Fin nS)
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι nS) ρ)
    (hp : Irreducible p) (hS : nS = p^(exp+1)) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, fJ (star t) = star (fJ t)) (hπ : Associated (star π) π) (m : ℕ)
    (root : ζ ^ nS = 1) (unitary : ζ * star ζ = 1)
    (split : ∀ v, PositiveQuotient.SplitTerms (F.pos v))
    (K : ∀ e : Ω, Integral a ν (character root (label e)) F L₀ π m fJ Y) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι nS)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      ∀ e : Ω,
        (∀ i : ι, specialize root (label e) (generator R nS i) = ζ ^ (label e i).val) ∧
        ρ.comp (specialize root (label e)) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize root (label e))) ≃ₗ[R] FibreSubgroup.Sel (K e).fibre) ∧
        (letI : Module J (Coker (Δ.map (specialize root (label e)))) :=
            Module.compHom (Coker (Δ.map (specialize root (label e)))) fJ
         Nonempty (Coker (Δ.map (specialize root (label e))) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup (K e).action inertia (K e).places) (Pruefer p)) (π ^ m))) := by

  have nu : ¬ IsUnit (p : R) := by
    intro u
    have z := u.map ρ
    rw [map_natCast,hc] at z
    exact not_isUnit_zero z
  obtain ⟨Δ,src,sk,minimal,all⟩ :=
    D.common_matrix b cover sites p chain nu starf hπ m (I → R) Y
  refine ⟨Δ,src,sk,?_,fun e => ⟨specialize_generator root (label e),
    (specialize_residue hp hS hc root (label e)).trans res.symm,?_⟩⟩
  · exact Matrix.ext fun i j => RingHom.mem_ker.mp (zero_mod_iff.mp minimal i j)
  · exact all (asTwist a ν _ F (specialize_star root (label e) unitary)
      ((K e).atCharacter split D.fixed))

set_option maxHeartbeats 2200000 in
/-- This form asks for local data only for the binary vectors used in the switch argument. -/
theorem binary_at_power
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι nS) ρ)
    (hp : Irreducible p) (hS : nS = p^(exp+1)) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, fJ (star t) = star (fJ t)) (hπ : Associated (star π) π) (m : ℕ)
    (root : ζ ^ nS = 1) (unitary : ζ * star ζ = 1)
    (split : ∀ v, PositiveQuotient.SplitTerms (F.pos v))
    (K : ∀ e : ι → Bool, Integral a ν (character root (bitVector nS e)) F L₀ π m fJ Y) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι nS)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      ∀ e : ι → Bool,
        (∀ i : ι, specialize root (bitVector nS e) (generator R nS i) = ζ ^ (bitVector nS e i).val) ∧
        ρ.comp (specialize root (bitVector nS e)) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize root (bitVector nS e))) ≃ₗ[R] FibreSubgroup.Sel (K e).fibre) ∧
        (letI : Module J (Coker (Δ.map (specialize root (bitVector nS e)))) :=
            Module.compHom (Coker (Δ.map (specialize root (bitVector nS e)))) fJ
         Nonempty (Coker (Δ.map (specialize root (bitVector nS e))) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup (K e).action inertia (K e).places) (Pruefer p)) (π ^ m))) := by

  exact chosen_integral (bitVector nS) D b cover sites ρ res hp hS hc chain starf hπ m root unitary split K


end ChosenFamily

section BaselineFamily
open Boundary ContinuousFibre ResidualRows Normalize Duality Matrix

variable {R k Γ S W I ι d J Y Λ Z : Type*}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [Group Γ] [Fintype S] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  [CommRing J] [StarRing J] [AddCommGroup Y] [Module J Y] [Group Λ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p exp nS : ℕ} [NeZero nS] {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι nS}
  {Q : FixedDiagram A N O a ν} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches ι nS)) (I → GroupRing R (Switches ι nS))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches ι nS)}
  {χ₀ : Γ →* k} {redV : (I → GroupRing R (Switches ι nS)) →+ W}
  {n : ℕ} {ω : Γ →* ZMod n} {hn : 0 < n}
  {T : MixedTrace.Data A ω N O} {φ : ZMod n →+* GroupRing R (Switches ι nS)}
  {red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀}
  {charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ χ₀ Q.source G}
  {π : J} {fJ : J →+* R}
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ} {u : J} {m : ℕ}


set_option maxHeartbeats 3000000 in
theorem baseline_at_power
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι nS) ρ)
    (hp : Irreducible p) (hS : nS = p^(exp+1)) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, fJ (star t) = star (fJ t))
    (root : u ^ nS = 1) (unitary : u * star u = 1) (diff : u - 1 = π)
    {Y₀ : Layers a ν L₀ N π m fJ Y} (P : Baseline Q Y₀) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι nS)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      ∀ e : ι → Fin nS,
        (∀ i : ι, specialize (reduced_root fJ root) e (generator R nS i) = fJ u ^ (e i).val) ∧
        ρ.comp (specialize (reduced_root fJ root) e) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize (reduced_root fJ root) e)) ≃ₗ[R] FibreSubgroup.Sel (Q.fibre (character (reduced_root fJ root) e))) ∧
        (letI : Module J (Coker (Δ.map (specialize (reduced_root fJ root) e))) :=
            Module.compHom (Coker (Δ.map (specialize (reduced_root fJ root) e))) fJ
         Nonempty (Coker (Δ.map (specialize (reduced_root fJ root) e)) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup (Y₀.twisted (character root e)) inertia (P.places (character root e))) (Pruefer p)) (π ^ m))) := by
  have split : ∀ v, PositiveQuotient.SplitTerms (Q.source.pos v) :=
    fun v => PositiveQuotient.split_terms red.ρ red.surj D.nil.choose_spec (charts v).terms
  have h : fJ u * star (fJ u) = 1 := by rw [← starf, ← map_mul, unitary, map_one]
  exact chosen_integral (fun e : ι → Fin nS => e) D b cover sites ρ res hp hS hc chain starf
    (uniformizer_associated unitary diff) m (reduced_root fJ root) h split
    (fun e => P.integral (character root e) (character (reduced_root fJ root) e)
      (character_lift root fJ e) (character_low root diff e))


end BaselineFamily

section GeometricFamily
open Boundary ContinuousFibre ResidualRows Normalize Duality Matrix

variable {R k Γ S W I ι d Λ Z : Type*} {J U E : Type}
  [CommRing R] [StarRing R] [Finite R] [Field k] [StarRing k] [TrivialStar k] [Finite k]
  [Finite W] [Nontrivial W] [Group Γ] [Fintype S] [AddCommGroup W] [Module k W]
  [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  [CommRing J] [StarRing J] [AddCommGroup U] [Module J U] [AddCommGroup E] [Group Λ]
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {p exp nS : ℕ} [NeZero nS] {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι nS}
  {Q : FixedDiagram A N O a ν} {L₀ : Γ →* Module.End k W}
  {G : Diagram A L₀ N O}
  {f : Translation.Form (GroupRing R (Switches ι nS)) (I → GroupRing R (Switches ι nS))}
  {f₀ : Translation.Form k W} {χ : Γ →* GroupRing R (Switches ι nS)}
  {χ₀ : Γ →* k} {redV : (I → GroupRing R (Switches ι nS)) →+ W}
  {n : ℕ} {ω : Γ →* ZMod n} {hn : 0 < n}
  {T : MixedTrace.Data A ω N O} {φ : ZMod n →+* GroupRing R (Switches ι nS)}
  {red : Chart.Transition redV f χ f₀ χ₀ (universal a ν) L₀}
  {charts : Chart.Family redV (RingHom.ker red.ρ) f χ f₀ χ₀ Q.source G}
  {π : J}
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ} {u : J} {m : ℕ}

  {Jact : Γ →* Module.End J U} {geom : Γ →* AddMonoid.End E}
  {Z₀ : KummerPreimage.Tower π Jact N geom}
  (c : Z₀.Compatible) (B : KummerControl.Level π m Jact (specialized a ν 1))
  (B₀ : KummerControl.Level π 1 Jact L₀)
  {digits : KummerPreimage.Digits π} {hm : 0 < m}

set_option maxHeartbeats 3500000 in
theorem geometric_at_power
    (D : T.Input hn φ red charts) (b : Basis d k (GlobalSelmer G))
    (cover : AllPlaces.Cover q N M inertia) (sites : AllPlaces.Retained A O q M)
    (ρ : R →+* k) (res : red.ρ = residue (Switches ι nS) ρ)
    (hp : Irreducible p) (hS : nS = p^(exp+1)) (hc : (p : k) = 0)
    (chain : ∀ x y : R, x ∣ y ∨ y ∣ x)
    (starf : ∀ t, B.ρ (star t) = star (B.ρ t))
    (root : u ^ nS = 1) (unitary : u * star u = 1) (diff : u - 1 = π)
    (P : GeometricPlaces c B B₀ Q digits hm) :
    ∃ Δ : Matrix d d (GroupRing R (Switches ι nS)),
      D.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map red.ρ = 0 ∧
      ∀ e : ι → Fin nS,
        (∀ i : ι, specialize (reduced_root B.ρ root) e (generator R nS i) = B.ρ u ^ (e i).val) ∧
        ρ.comp (specialize (reduced_root B.ρ root) e) = red.ρ ∧
        Nonempty (Kernel (Δ.map (specialize (reduced_root B.ρ root) e)) ≃ₗ[R] FibreSubgroup.Sel (Q.fibre (character (reduced_root B.ρ root) e))) ∧
        (letI : Module J (Coker (Δ.map (specialize (reduced_root B.ρ root) e))) :=
            Module.compHom (Coker (Δ.map (specialize (reduced_root B.ρ root) e))) B.ρ
         Nonempty (Coker (Δ.map (specialize (reduced_root B.ρ root) e)) ≃ₗ[J] ModScalar
           (StarDual (sites.subgroup ((geometricLayers c B B₀).twisted (character root e)) inertia ((P.baseline c B B₀ charts).places (character root e))) (Pruefer p)) (π ^ m))) := by
  exact baseline_at_power D b cover sites ρ res hp hS hc chain starf root unitary diff
    (P.baseline c B B₀ charts)


end GeometricFamily


section RankTwo
open Selmer.SwitchRing.Frame
open Matrix Normalize Boundary ContinuousFibre KummerControl
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p nS exp m : ℕ} [NeZero nS] [IsDomain J] (C : Cyclo.Data J k nS) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι nS) (d : Γ →* J)
  (prime : Function.Surjective (Int.cast : ℤ → k))

open Duality ResidualRows
variable {a d} (hp : Irreducible p) (hS : nS = p^(exp+1))
  (primitive : IsPrimitiveRoot C.u nS) {r : ℕ} (bound : m ≤ nS.totient*r) (ha : HasDet a d)
variable [Finite k] {S : Type*} [Fintype S] {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  {Q : FixedDiagram A N O (reduce a (C.fJ m)) ν}
  {G : Diagram A (action a C.ρ) N O}
  {ω : Γ →* ZMod (p^r)} (trace : MixedTrace.Data A ω N O)
  (charts : Chart.Family (reduceV C hm ι) (RingHom.ker (ρ C hm ι))
    (form (B C m ι)) (bigChar C d ι m) (form k) (smallChar C d) Q.source G)
  {H : ScalarRealization.Conditions (smallChar C d) N}
  {K : ∀ v, ScalarRealization.Conditions ((smallChar C d).comp (A.loc v)) (O v)}
  {I : ∀ v, (K v).H2 →ₗ[k] k}


def traceScalar : ZMod (p^r) →+* C.R m :=
  (C.down bound).comp (scalarAt C hp hS primitive r)

def traceMap (ι : Type*) [Fintype ι] [DecidableEq ι] : ZMod (p^r) →+* B C m ι :=
  (SwitchRing.scalar _).comp (traceScalar C hp hS primitive bound)

set_option maxHeartbeats 3000000 in
theorem trace_input
    (large : 2 < p) (det : ∀ g, traceScalar C hp hS primitive bound (ω g) = C.fJ m (d g))
    (s : S) (silent : (G.pos s).u0 = ⊥)
    (D : ArithDual.Cohomology G (small_sim C hm ν prime ha) H K I)
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (nz : C.residue hm (traceScalar C hp hS primitive bound (trace.inv v z)) ≠ 0) :
    trace.Input (pow_pos (Nat.pos_of_ne_zero hp.ne_zero) r) (traceMap C hp hS primitive bound ι)
      (transition C hm a ν d prime) charts := by
  have hz : ρ C hm ι (traceMap C hp hS primitive bound ι (trace.inv v z)) ≠ 0 := by
    change ρ C hm ι (SwitchRing.scalar _ (traceScalar C hp hS primitive bound (trace.inv v z))) ≠ 0
    rwa [reduce_scalar]
  exact MixedTrace.Data.Input.of_silent trace (pow_pos (Nat.pos_of_ne_zero hp.ne_zero) r) (traceMap C hp hS primitive bound ι) (transition C hm a ν d prime) charts (sim C ν ha m)
    (fun g => congrArg (SwitchRing.scalar _) (det g))
    (SwitchRing.unit hp (switches_primary hS) (char_p C hS) (C.residue_onto hm) (C.nilpotent hm))
    (odd hp large (char_p C hS))
    (fun x => ((QuotientKernel.vector (ι := Two) (surj (ι := ι) C hm)).kernel x).mp)
    _ _ nonzero s silent D v z hz

variable {E : Type} [AddCommGroup E] {geom : Γ →* AddMonoid.End E}
  {W : KummerPreimage.Tower C.π (integral a) N geom} (c : W.Compatible)
  {Λ Z t : Type*} [Group Λ] [Fintype t] [DecidableEq t]
  {q : Λ →* Γ} {M : Λ → Filter Λ} {inertia : Z → Subgroup Λ}
  (P : GeometricPlaces c (atLevel C a ν m) (atResidue C a) Q (C.digits prime) hm)
  (b : Basis t k (GlobalSelmer G))
  (sites : AllPlaces.Retained A O q M)

set_option maxHeartbeats 3200000 in
def SimultaneousPower : Prop :=
  ∃ data : trace.Input (pow_pos (Nat.pos_of_ne_zero hp.ne_zero) r)
      (traceMap C hp hS primitive bound ι) (transition C hm a ν d prime) charts,
  ∃ Δ : Matrix t t (B C m ι),
    data.model.Realizes b Δ ∧ Δᴴ = -Δ ∧ Δ.map (ρ C hm ι) = 0 ∧
    ∀ e : ι → Fin nS,
      (∀ i : ι, specialize (C.reduced_root m) e (generator (C.R m) nS i) =
        C.fJ m C.u ^ (e i).val) ∧
      (C.residue hm).comp (specialize (C.reduced_root m) e) = ρ C hm ι ∧
      Nonempty (Kernel (Δ.map (specialize (C.reduced_root m) e)) ≃ₗ[C.R m]
        FibreSubgroup.Sel (Q.fibre (character (C.reduced_root m) e))) ∧
      (letI : Module J (Coker (Δ.map (specialize (C.reduced_root m) e))) :=
          Module.compHom (Coker (Δ.map (specialize (C.reduced_root m) e))) (C.fJ m)
       Nonempty (Coker (Δ.map (specialize (C.reduced_root m) e)) ≃ₗ[J] ModScalar
         (StarDual (sites.subgroup
           ((geometricLayers c (atLevel C a ν m) (atResidue C a)).twisted (character C.root e))
           inertia
           ((P.baseline (red := transition C hm a ν d prime) c (atLevel C a ν m)
             (atResidue C a) charts).places (character C.root e))) (Pruefer p)) (C.π ^ m)))

set_option maxHeartbeats 5000000 in
theorem frame_family (cover : AllPlaces.Cover q N M inertia)
    (large : 2 < p) (det : ∀ g, traceScalar C hp hS primitive bound (ω g) = C.fJ m (d g))
    (s : S) (silent : (G.pos s).u0 = ⊥)
    (D : ArithDual.Cohomology G (small_sim C hm ν prime ha) H K I)
    (v : S) (z : MixedTrace.cycles (ω.comp (A.loc v)) (O v))
    (nz : C.residue hm (traceScalar C hp hS primitive bound (trace.inv v z)) ≠ 0) :
    (p^exp < m → Function.Injective (specialize (ι := ι) (C.reduced_root m))) ∧
    SimultaneousPower (inertia := inertia) C hm ν prime hp hS primitive bound trace charts c P b sites := by
  let data := trace_input C hm ν prime hp hS primitive bound ha trace charts large det s silent D v z nz
  refine ⟨fun h => specialization_injective C hp hS primitive m h, data, ?_⟩
  exact geometric_at_power c (atLevel C a ν m) (atResidue C a) data b cover sites
    (C.residue hm) rfl hp hS (char_p C hS) (C.chain m) (C.starf m) C.root C.unitary rfl P


end RankTwo


section SwitchCoordinates
variable {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]

theorem coeff_scalar_mul (a : R) (x : GroupRing R G) (g : G) :
    coeff (SwitchRing.scalar G a * x) g = a * coeff x g := by
  change coeff (term 1 a * x) g = _
  rw [coeff_mul, Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp
  · intro j _ hj
    simp [hj]

variable {J k : Type*} [CommRing J] [StarRing J] [Field k] {p a N : ℕ}
    (A : Cyclo.Data J k N) (hp : Irreducible p) (hN : N = p^(a+1))
    [IsDomain J] (primitive : IsPrimitiveRoot A.u N) [Finite k] (size : Nat.card k = p)

/-- Freeness of the switch algebra over the scalar ring at full precision. -/
def groupCoordinates (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (r : ℕ) :
    letI : Module (ZMod (p ^ r)) (GroupRing (A.R (N.totient*r)) G) :=
      Module.compHom _ ((SwitchRing.scalar G).comp (scalarAt A hp hN primitive r))
    (G → Fin N.totient → ZMod (p ^ r)) ≃ₗ[ZMod (p ^ r)] GroupRing (A.R (N.totient*r)) G := by
  letI : Module (ZMod (p ^ r)) (GroupRing (A.R (N.totient*r)) G) :=
    Module.compHom _ ((SwitchRing.scalar G).comp (scalarAt A hp hN primitive r))
  letI : Module (ZMod (p ^ r)) (A.R (N.totient*r)) :=
    Module.compHom _ (scalarAt A hp hN primitive r)
  let E := coordinates A hp hN primitive size r
  refine { toFun := fun x => fun g => E (x g)
           invFun := fun y g => E.symm (coeff y g)
           left_inv := fun x => funext fun g => E.symm_apply_apply (x g)
           right_inv := fun y => SwitchRing.ext fun g => E.apply_symm_apply (coeff y g)
           map_add' := fun x y => SwitchRing.ext fun g => map_add E (x g) (y g)
           map_smul' := ?_ }
  intro c x
  apply SwitchRing.ext
  intro g
  change E (c • x g) = coeff (SwitchRing.scalar G (scalarAt A hp hN primitive r c) * _) g
  rw [coeff_scalar_mul, map_smul]
  rfl

end SwitchCoordinates

section Lower
variable {p a N : ℕ} [NeZero p] [NeZero N] (hN : N = p^(a+1))

include hN in
omit [NeZero p] [NeZero N] in
theorem order_dvd : p ∣ N := by rw [hN,pow_succ']; exact dvd_mul_right _ _

/-- Reduction of switch exponents to their first digit. -/
def lowerExponent : Fin N →+* Fin p where
  toFun i := ⟨i.val%p, Nat.mod_lt _ (NeZero.pos p)⟩
  map_zero' := Fin.ext (by simp)
  map_one' := Fin.ext (by simp [Fin.val_one',Nat.mod_mod_of_dvd _ (order_dvd hN)])
  map_add' x y := Fin.ext (by
    simp only [Fin.val_add,Nat.mod_mod_of_dvd _ (order_dvd hN), ← Nat.add_mod])
  map_mul' x y := Fin.ext (by
    simp only [Fin.val_mul,Nat.mod_mod_of_dvd _ (order_dvd hN), ← Nat.mul_mod])

open Multiplicative Additive

variable {ι Γ : Type*} [Group Γ]
def lowerSwitches : Switches ι N →* Switches ι p where
  toFun g := ofAdd (fun i => lowerExponent hN (g.toAdd i))
  map_one' := by
    apply toAdd.injective
    funext i
    exact map_zero (lowerExponent hN)
  map_mul' g t := by
    apply toAdd.injective
    funext i
    exact map_add (lowerExponent hN) (g.toAdd i) (t.toAdd i)

open Frame.Arithmetic

theorem lower_nu (ψ : ι → Additive Γ →+ Fin N) (g : Γ) :
    lowerSwitches hN (ν ψ g) =
      ν (fun i => (lowerExponent hN).toAddMonoidHom.comp (ψ i)) g := by
  apply toAdd.injective
  funext i
  exact map_neg (lowerExponent hN) (ψ i (ofMul g))

variable {C : Type*} [CommRing C] (hc : (p : C) = 0)

include hc hN in
omit [NeZero p] [NeZero N] in
theorem cast_order_zero : (N : C) = 0 := by
  rw [hN,Nat.cast_pow,hc,zero_pow (by omega)]

include hc in
theorem cast_lower (i : Fin N) : ((lowerExponent hN i).val : C) = (i.val : C) := by
  change ((i.val % p : ℕ) : C) = (i.val : C)
  calc
    _ = ((i.val % p + p * (i.val / p) : ℕ) : C) := by
      rw [Nat.cast_add,Nat.cast_mul,hc,zero_mul,add_zero]
    _ = _ := by rw [Nat.mod_add_div]

theorem prefix_lower [Fintype ι] (t : ι → C) (sq : ∀ i, t i ^ 2 = 0)
    (g : Switches ι N) :
    «prefix» t sq (cast_order_zero hN hc) g = «prefix» t sq hc (lowerSwitches hN g) := by
  rw [prefix_apply,prefix_apply]
  apply Finset.prod_congr rfl
  intro i _
  change _ = 1 + (lowerExponent hN (g.toAdd i)).val • t i
  rw [nsmul_eq_mul,nsmul_eq_mul,cast_lower hN hc]

open DualNumber TrivSqZeroExt
include hc in
theorem prefix_total_lower [Fintype ι] (ψ : ι → Additive Γ →+ Fin N)
    (t : ι → C[ε]) (sq : ∀ i, t i ^ 2 = 0) (hn : (N : C[ε]) = 0)
    (h : ι) (eps : t h = ε) (other : ∀ i, i ≠ h → (t i).snd = 0) (g : Γ) :
    («prefix» t sq hn (ν ψ g)).snd =
      -((lowerExponent hN (ψ h (ofMul g))).val : C) * («prefix» t sq hn (ν ψ g)).fst := by
  rw [cast_lower hN hc]
  exact prefix_total ψ t sq hn h eps other g

end Lower


section Characters
variable {R : Type*} [CommRing R] {ζ : R} {p a N : ℕ} {ι : Type*}

theorem power_mod (root : ζ ^ N = 1) (n : ℕ) : ζ ^ (n % N) = ζ ^ n := by
  calc
    _ = ζ ^ (n % N + N * (n / N)) := by rw [pow_add,pow_mul,root,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

/-- A matching normalized power-residue symbol retains its first digit after lowering. -/
theorem residue_label [NeZero p] [NeZero N] (hN : N = p^(a+1)) (root : ζ ^ N = 1)
    (i : Fin N) (x : R) (q : ℕ) (divisibility : N ∣ q - 1)
    (label : ζ ^ i.val = x ^ ((q - 1) / N)) :
    (ζ ^ (p^a)) ^ (lowerExponent hN i).val = x ^ ((q - 1) / p) := by
  have h : (ζ ^ (p^a)) ^ p = 1 := by rw [← pow_mul, ← pow_succ, ← hN,root]
  have div : (q - 1) / p = (q - 1) / N * p^a := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos p)
    rw [Nat.mul_div_cancel' ((order_dvd hN).trans divisibility),
      mul_left_comm, ← pow_succ', ← hN, mul_comm, Nat.mul_div_cancel' divisibility]
  change (ζ ^ (p^a)) ^ (i.val % p) = _
  rw [power_mod h, ← pow_mul, mul_comm, pow_mul,label,div,pow_mul]

variable [NeZero N] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem character_product (root : ζ ^ N = 1) (e : ι → Fin N) (g : Switches ι N) :
    character root e g = ∏ i, (ζ ^ (e i).val) ^ (g.toAdd i).val := by
  change ζ ^ (∑ i, g.toAdd i * e i).val = _
  have h (s : Finset ι) :
      ζ ^ (∑ i ∈ s, g.toAdd i * e i).val = ∏ i ∈ s, (ζ ^ (e i).val) ^ (g.toAdd i).val := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Fin.val_add, power_mod root, pow_add,
        ih, Fin.val_mul, power_mod root, mul_comm (g.toAdd i).val, pow_mul]
  exact h _

variable {J k : Type*} [CommRing J] [StarRing J] [Field k] (C : Cyclo.Data J k N)
    (hp : Irreducible p) (hN : N = p^(a+1))
    [IsDomain J] (primitive : IsPrimitiveRoot C.u N)

include hp hN primitive in
/-- The threshold for all switches is also necessary if there is a generator. -/
theorem specialization_injective_iff [Nonempty ι] (m : ℕ) :
    Function.Injective (specialize (ι := ι) (C.reduced_root m)) ↔ p^a < m := by
  refine ⟨fun hinj => ?_, specialization_injective C hp hN primitive m⟩
  by_contra! hle
  have hpp := (Nat.irreducible_iff_nat_prime p).mp hp
  let e : ι → Fin N := fun _ => ⟨p^a, by rw [hN]; exact Nat.pow_lt_pow_right hpp.one_lt (by omega)⟩
  have eq : character (C.reduced_root m) e = character (C.reduced_root m) (0 : ι → Fin N) := by
    apply MonoidHom.ext
    intro g
    rw [character_product, character_product]
    simp [e,(power_eq_one C hp hN primitive a m le_rfl).mpr hle]
  have he : e = 0 := hinj (congrArg eval eq)
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (pow_pos hpp.pos a).ne' (congrArg Fin.val (congrFun he i))

end Characters

end ECPoints.PrimePowerSwitch
