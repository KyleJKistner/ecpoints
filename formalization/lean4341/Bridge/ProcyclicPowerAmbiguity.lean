import Bridge.Model
import Selmer.CycloDigits

/-!
# Abstract ambiguity of a completed cyclotomic action

This is an algebraic example only. It gives neither an example nor
a frequency assertion for any actual Selmer group. On a single
elementary abelian group of rank two, the regular length-two action
and the split residue action have different dimensions modulo π.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 5000

namespace ECPoints.Coef.Ambiguity
open Selmer

variable {p n : ℕ} [Fact p.Prime] (K : Model p n)
local notation "C" => K.C
local notation "J" => K.A
local notation "Q₀" => Cyclo.Data.R K.C 2

/-- Conjugation acts by minus one on π/π², so every fixed multiple of π
vanishes there when the residue characteristic is odd. -/
theorem fixed_dvd (odd : 3 ≤ p) {y : J} (hy : star y = y) (hd : K.C.π ∣ y) :
    K.C.π ^ 2 ∣ y := by
  obtain ⟨x,rfl⟩ := hd
  have e : star K.C.π = -(K.C.π * star K.C.u) := by
    change star (K.C.u - 1) = -((K.C.u - 1) * star K.C.u)
    rw [star_sub,star_one,sub_mul,K.C.unitary,one_mul,neg_sub]
  have ex : x = -(star x * star K.C.u) := by
    apply K.C.uniformizer.regular
    change K.C.π * x = K.C.π * -(star x * star K.C.u)
    rw [← hy,star_mul,e]
    ring
  have hx : K.C.ρ x = -(K.C.ρ x) := by
    have h := congrArg K.C.ρ ex
    rwa [map_neg,map_mul,K.C.rho_star ZMod.intCast_surjective,
      K.C.rho_star ZMod.intCast_surjective,K.C.u_one,mul_one] at h

  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) odd
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr h
  have hz : (2 : ZMod p) * K.C.ρ x = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hx
  rw [sq]
  exact mul_dvd_mul_left _ ((K.C.kernel x).mp
    ((mul_eq_zero.mp hz).resolve_left h2))

theorem p_dvd (odd : 3 ≤ p) : K.C.π ^ 2 ∣ (p : J) :=
  fixed_dvd K odd (star_natCast _) ((K.C.kernel _).mp (by rw [map_natCast,ZMod.natCast_self]))

theorem p_kills (odd : 3 ≤ p) (x : Q₀) : p • x = 0 := by
  rw [nsmul_eq_mul,← map_natCast (K.C.fJ 2),(K.C.ker _ _).mpr (p_dvd K odd),zero_mul]


@[instance_reducible] def vector (odd : 3 ≤ p) : Module (ZMod p) (Q₀) :=
  AddCommGroup.zmodModule (p_kills K odd)

@[instance_reducible] def regular : Module J (Q₀) :=
  Module.compHom (Q₀) (K.C.fJ 2)

@[instance_reducible] def split (odd : 3 ≤ p) : Module J (Q₀) :=
  letI : Module (ZMod p) (Q₀) := vector K odd
  Module.compHom (Q₀) K.C.ρ

theorem card_two : Nat.card (Q₀) = p ^ 2 := by
  rw [K.C.card,Nat.card_eq_fintype_card,ZMod.card]

private def squareAux {W : Type} [AddCommGroup W] [Finite W]
    [Module (ZMod p) W] (odd : 3 ≤ p) (hc : Nat.card W = p ^ 2) :
    W ≃+ (ZMod p × ZMod p) := by
  have h : Module.finrank (ZMod p) W = 2 := by
    have h0 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)
    rw [hc,Nat.card_eq_fintype_card,ZMod.card] at h0
    exact Nat.pow_right_injective (by omega : 1 < p) h0.symm
  exact (LinearEquiv.ofFinrankEq (R := ZMod p) (M := W) (M' := ZMod p × ZMod p)
    (by rw [h,Module.finrank_prod,Module.finrank_self])).toAddEquiv

def square (odd : 3 ≤ p) : (Q₀) ≃+ (ZMod p × ZMod p) :=
  @squareAux p _ (Q₀) _ _ (vector K odd) odd (card_two K)

variable (V : Type) [AddCommGroup V]

def multiples [Module J V] : AddSubgroup V :=
  (DistribSMul.toAddMonoidHom V K.C.π).range

def size (L : Module J V) : ℕ :=
  letI := L
  Nat.card (V ⧸ multiples K V)


theorem regular_size : size K (Q₀) (regular K) = p := by
  let r := (K.C.residue (m := 2) (by decide)).toAddMonoidHom
  have e : @multiples p n _ K (Q₀) _ (regular K) = r.ker := by
    ext x
    change (∃ y : (Q₀), K.C.fJ 2 K.C.π * y = x) ↔ K.C.residue (by decide) x = 0
    rw [K.C.residue_kernel]
    exact exists_congr fun _ => eq_comm
  change Nat.card ((Q₀) ⧸ @multiples p n _ K (Q₀) _ (regular K)) = p
  rw [e,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective r
    (K.C.residue_onto (by decide))).toEquiv,Nat.card_eq_fintype_card,ZMod.card]

theorem split_size (odd : 3 ≤ p) : size K (Q₀) (split K odd) = p ^ 2 := by
  let : Module (ZMod p) (Q₀) := vector K odd
  have e : @multiples p n _ K (Q₀) _ (split K odd) = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨x,rfl⟩
    change K.C.ρ K.C.π • x = 0
    rw [K.C.pi_zero,zero_smul]
  change Nat.card ((Q₀) ⧸ @multiples p n _ K (Q₀) _ (split K odd)) = p ^ 2
  rw [e,Nat.card_congr (QuotientAddGroup.quotientBot (G := Q₀)).toEquiv,card_two]


variable {V} {W : Type} [AddCommGroup W]

theorem size_eq [L : Module J V] [R : Module J W] (e : V ≃ₗ[J] W) :
    size K V L = size K W R := by
  have h : (multiples K V).map e.toAddEquiv = multiples K W := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨e x,(e.map_smul K.C.π x).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨_,⟨x,rfl⟩,e.map_smul K.C.π x⟩
  exact Nat.card_congr (QuotientAddGroup.congr _ _ e.toAddEquiv h).toEquiv

theorem size_transfer [L : Module J W] (e : V ≃+ W) :
    size K V (e.module J) = size K W L :=
  letI := e.module J
  size_eq K (e.linearEquiv J)

theorem size_prod [L : Module J V] [R : Module J W] :
    size K (V × W) inferInstance = size K V L * size K W R := by
  have h : multiples K (V × W) = (multiples K V).prod (multiples K W) := by
    ext x
    constructor
    · rintro ⟨⟨v,w⟩,rfl⟩
      exact ⟨⟨v,rfl⟩,⟨w,rfl⟩⟩
    · rintro ⟨⟨v,hv⟩,⟨w,hw⟩⟩
      exact ⟨(v,w),Prod.ext hv hw⟩
  unfold size
  rw [h,Nat.card_congr (QuotientAddGroup.prodEquiv _ _),Nat.card_prod]


/-- A two-dimensional elementary abelian group admits actions with
different residue sizes. This applies to any of its additive models. -/
theorem pair (odd : 3 ≤ p) (e : V ≃+ (ZMod p × ZMod p)) :
    ∃ L R : Module J V, size K V L = p ∧ size K V R = p ^ 2 := by
  let t := e.trans (square K odd).symm
  exact ⟨_,_,(@size_transfer p n _ K V _ (Q₀) _ (regular K) t).trans
      (regular_size K),
    (@size_transfer p n _ K V _ (Q₀) _ (split K odd) t).trans (split_size K odd)⟩

/-- A direct summand yields the same discrepancy, multiplied by the
residue size of the unchanged complement. -/
theorem summand [L : Module J V] (odd : 3 ≤ p) (e : W ≃+ (V × (ZMod p × ZMod p))) :
    ∃ P Q : Module J W, size K W P = size K V L * p ∧
      size K W Q = size K V L * p ^ 2 := by
  obtain ⟨P,Q,hP,hQ⟩ := pair K odd (AddEquiv.refl (ZMod p × ZMod p))
  have step (S : Module J (ZMod p × ZMod p)) :
      ∃ R : Module J W, size K W R = size K V L * size K _ S := by
    let := S
    exact ⟨_,(size_transfer K e).trans (size_prod K)⟩
  obtain ⟨P',hP'⟩ := step P
  obtain ⟨Q',hQ'⟩ := step Q
  exact ⟨P',Q',hP'.trans (congrArg (size K V L * ·) hP),
    hQ'.trans (congrArg (size K V L * ·) hQ)⟩


/-- Distinguish by a cardinal retained by every linear equivalence. -/
def Different (P Q : Module J W) : Prop :=
  ∀ e : W ≃+ W, ¬ ∀ (r : J) (x : W),
    e (letI := P; r • x) = (letI := Q; r • e x)

lemma different {P Q : Module J W} (h : size K W P ≠ size K W Q) :
    Different K P Q := by
  intro e he
  have hmap : (@multiples p n _ K W _ P).map e = @multiples p n _ K W _ Q := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨e x,(he K.C.π x).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨_,⟨x,rfl⟩,he K.C.π x⟩
  exact h (Nat.card_congr (QuotientAddGroup.congr _ _ e hmap).toEquiv)

variable (p) (k : ℕ)

theorem standard_pair (odd : 3 ≤ p) :
    let B := standard p k
    let U := ZMod p × ZMod p
    ∃ P Q : Module B.A U, size B U P = p ∧ size B U Q = p ^ 2 ∧ Different B P Q := by
  obtain ⟨P,Q,hP,hQ⟩ := pair (standard p k) odd (AddEquiv.refl (ZMod p × ZMod p))
  exact ⟨P,Q,hP,hQ,different _ (by rw [hP,hQ,sq]; nlinarith)⟩


theorem standard_summand [L : Module (standard p k).A V] (odd : 3 ≤ p)
    (e : W ≃+ (V × (ZMod p × ZMod p))) (fin : Finite (V ⧸ multiples (standard p k) V)) :
    let B := standard p k
    ∃ P Q : Module B.A W, size B W P = size B V L * p ∧
      size B W Q = size B V L * p ^ 2 ∧ Different B P Q := by
  obtain ⟨P,Q,hP,hQ⟩ := summand (standard p k) odd e
  have h : 0 < size (standard p k) V L := Nat.card_pos
  refine ⟨P,Q,hP,hQ,different _ ?_⟩
  rw [hP,hQ]
  exact ne_of_lt (Nat.mul_lt_mul_of_pos_left (by rw [sq]; nlinarith) h)

end ECPoints.Coef.Ambiguity

#print axioms ECPoints.Coef.Ambiguity.fixed_dvd
#print axioms ECPoints.Coef.Ambiguity.p_dvd
#print axioms ECPoints.Coef.Ambiguity.square
#print axioms ECPoints.Coef.Ambiguity.regular_size
#print axioms ECPoints.Coef.Ambiguity.split_size
#print axioms ECPoints.Coef.Ambiguity.size_eq
#print axioms ECPoints.Coef.Ambiguity.size_prod
#print axioms ECPoints.Coef.Ambiguity.standard_pair
#print axioms ECPoints.Coef.Ambiguity.standard_summand
