import Selmer.KummerActionRefine
import Selmer.MarkedPair

/-!
# Marked field roots on enlarged local records

At each new marked prime q take a nonidentity q-th root of unity
and a p-th root of q. Exact order and reduction of the former follow
from the residue characteristic. The character on the field group
does not involve the added unramified coordinate.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerAction
open Boundary LocalQuotient Cyclotomic Inflation

variable {k F Γ S : Type*} [Field k] [Field F] [Group Γ]
  {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S}
  {v : S} {q : ℕ} {old : Finset S}

namespace Site
variable (C : Site D L A v q)
include C

theorem qeq : q = C.e * D.p + 1 := C.size.trans (by rw [Nat.mul_comm,Nat.add_comm])

theorem qpos : 0 < q := by rw [C.qeq]; exact Nat.succ_pos _

theorem prime_divisor {a : ℕ} (h : a ∣ q) (lt : a < q) : a = 1 := by
  obtain ⟨b,hb⟩ := h
  have hq : (q : C.K) = 0 := (C.char _).mpr (dvd_refl _)
  simp only [hb,Nat.cast_mul] at hq
  rcases mul_eq_zero.mp hq with ha|hz
  · have pos : 0 < a := Nat.pos_of_ne_zero fun eq =>
      C.qpos.ne' (by rw [hb,eq,Nat.zero_mul])
    exact False.elim ((Nat.not_le_of_lt lt) (Nat.le_of_dvd pos ((C.char _).mp ha)))
  · obtain ⟨m,hm⟩ := (C.char _).mp hz
    rw [hm,Nat.mul_left_comm] at hb
    exact Nat.dvd_one.mp ⟨m,Nat.mul_left_cancel C.qpos ((Nat.mul_one q).trans hb)⟩

theorem exact_order {E : Type*} [Monoid E] (x : E)
    (hx : x^q = 1) (hne : x ≠ 1) :
    ∀ a : ℕ, 0 < a → a < q → x^a ≠ 1 := by
  classical
  intro a ha lt he
  have h : ∃ d : ℕ, 0 < d ∧ x^d = 1 := ⟨a,ha,he⟩
  let d := Nat.find h
  have hd : 0 < d ∧ x^d = 1 := Nat.find_spec h
  have dl : d < q := lt_of_le_of_lt (Nat.find_min' h ⟨ha,he⟩) lt
  have dvd : d ∣ q := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    by_contra ne
    have e : x^(q%d) = 1 := by
      have hq := congrArg (fun n : ℕ => x^n) (Nat.div_add_mod q d)
      change x^(d * (q/d) + q%d) = x^q at hq
      rwa [pow_add,pow_mul,hd.2,one_pow,one_mul,hx] at hq
    exact (Nat.not_le_of_lt (Nat.mod_lt q hd.1)) (Nat.find_min' h ⟨Nat.pos_of_ne_zero ne,e⟩)
  have hpow := hd.2
  rw [C.prime_divisor dvd dl,pow_one] at hpow
  exact hne hpow

theorem reduce_q (x : C.J.B) (hx : x^q = 1) : C.J.red x = 1 := by
  by_contra ne
  have h : C.J.red x ^ q = 1 := by rw [← map_pow,hx,map_one]
  have prim := C.exact_order _ h ne
  have ch := (C.char q).mpr (dvd_refl _)
  simp only [C.qeq] at h prim ch
  have e := (Cyclotomic.product h prim).trans ch
  have nz := sub_ne_zero.mpr (Ne.symm ne)
  apply (mul_ne_zero (pow_ne_zero _ nz) _) e
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi hz
  have a := Cyclotomic.geom_sub (C.J.red x) (i+1)
  rw [hz,mul_zero] at a
  exact prim (i+1) (Nat.succ_pos _) (Nat.succ_lt_succ (Finset.mem_range.mp hi))
    (sub_eq_zero.mp a.symm).symm

def reindex : Site D L A v (C.e * D.p + 1) where
  K := C.K
  fieldK := C.fieldK
  J := C.J
  char n := by rw [← C.qeq]; exact C.char n
  e := C.e
  size := by rw [Nat.mul_comm,Nat.add_comm]
  inertia := C.inertia
  frobenius := by rw [← C.qeq]; exact C.frobenius
  gen := C.gen

end Site

structure MarkedRoot (D : Roots k F) (q : ℕ) where
  x : F
  power : x^q = 1
  ne : x ≠ 1
  radical : Radical D q

namespace MarkedRoot
variable (M : MarkedRoot D q) (C : Site D L A v q)

def integral : C.J.B :=
  ⟨M.x,C.J.integral _ q C.qpos (by rw [M.power]; exact C.J.B.one_mem)⟩

theorem integral_power : M.integral C ^ q = 1 := by
  apply Subtype.ext
  rw [Subring.coe_pow,Subring.coe_one]
  exact M.power

def uniformizer : Uniformizer C.J C.e where
  pos := Nat.pos_of_ne_zero fun h => C.ne_one (by rw [C.qeq,h,Nat.zero_mul])
  x := M.integral C
  power := by rw [← C.qeq]; exact M.integral_power C
  primitive := by
    rw [← C.qeq]
    exact C.exact_order _ (M.integral_power C) (fun eq => M.ne (congrArg Subtype.val eq))
  red := C.reduce_q _ (M.integral_power C)
  ch := by
    rw [← C.qeq]
    intro a ha lt eq
    exact (Nat.not_le_of_lt lt) (Nat.le_of_dvd ha ((C.char a).mp eq))

def reindex : Radical D (C.e * D.p + 1) where
  α := M.radical.α
  power := by rw [← C.qeq]; exact M.radical.power
  hn := by rw [← C.qeq]; exact M.radical.hn

abbrev η := (M.uniformizer C).η (M.reindex C) L

variable {Y : Type} [CommRing Y] (P : ∀ v, Source Y (A.D v) (A.inertia v) (A.fr v))
  (toK : Y →+* k)

def gen (s : S) : Generator (sites A P) k s where
  generate := (P s).generate
  y a := toK ((P s).read a)
  add a b := by rw [(P s).read_mul,map_add]
  inert a ha := by rw [(P s).read_inert a ha,map_zero]
  fr := by
    change toK ((P s).read ((P s).q (P s).fr)) = 1
    rw [(P s).read_fr,map_one]

def mark : Cyclotomic.Mark D L (sites A P) v where
  e := C.e
  site := C.reindex.refine P
  root := M.uniformizer C
  radical := M.reindex C
  y := gen P toK v

end MarkedRoot

variable {Y : Type} [CommRing Y] (P : ∀ v, Source Y (A.D v) (A.inertia v) (A.fr v))
  (toK : Y →+* k)

structure MarkedRoots (B : Places D L A old) where
  first : MarkedRoot D (B.prime A.q₀)
  second : MarkedRoot D (B.prime A.q₁)
  coprime : (B.prime A.q₀).Coprime (B.prime A.q₁)

namespace MarkedRoots
variable {B : Places D L A old} (M : MarkedRoots B)

abbrev left := M.first.η (B.site A.q₀ (Or.inr (Or.inl rfl)))
abbrev right := M.second.η (B.site A.q₁ (Or.inr (Or.inr rfl)))

def fixed : Prop :=
  ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ g,
    M.right.ψ (A.loc v g) = M.left.ψ (A.loc v g)

def pair : Cyclotomic.Pair D L (sites A P) where
  first := M.first.mark (B.site A.q₀ (Or.inr (Or.inl rfl))) P toK
  second := M.second.mark (B.site A.q₁ (Or.inr (Or.inr rfl))) P toK
  coprime := by
    let s₀ := B.site A.q₀ (Or.inr (Or.inl rfl))
    let s₁ := B.site A.q₁ (Or.inr (Or.inr rfl))
    change (s₀.e * D.p + 1).Coprime (s₁.e * D.p + 1)
    rw [← s₀.qeq,← s₁.qeq]
    exact M.coprime

theorem apart : (M.pair P toK).Apart (B.family.refine P) := by
  intro w
  let s₀ := B.site A.q₀ (Or.inr (Or.inl rfl))
  let s₁ := B.site A.q₁ (Or.inr (Or.inr rfl))
  change (B.prime w).Coprime (s₀.e * D.p + 1) ∧ (B.prime w).Coprime (s₁.e * D.p + 1)
  rw [← s₀.qeq,← s₁.qeq]
  exact ⟨B.distinct w _ (Or.inr (Or.inl rfl)) (B.apart w).1,
    B.distinct w _ (Or.inr (Or.inr rfl)) (B.apart w).2⟩

end MarkedRoots

open Frobenius OldPrimes
variable {R W ι : Type*} [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} (c : Cochain f Γ ι)

/-- The old local condition passes both ways under enlargement of
local records, by surjectivity on the original decomposition images. -/
theorem old_iff (u : S → ι → W) :
    OldData (sites A P) old c u ↔ OldData A old c u := by
  constructor
  · intro h v
    constructor
    · intro g
      obtain ⟨a,rfl⟩ := (P v).onto_forget g
      exact (h v).1 a
    · intro g
      obtain ⟨a,rfl⟩ := (P v).onto_forget g
      exact (h v).2 a
  · intro h v
    exact ⟨fun g => (h v).1 ((P v).forget g),fun g => (h v).2 ((P v).forget g)⟩

namespace Family
variable (B : Family D L A old) (e : k →+* R) (eqχ : c.χ = D.cyclo L e)
  (u : S → ι → W)

/-- Coefficients agree even when the ring used to record the local
unramified character differs from the ring of the cochain. -/
theorem other_coeff (ho : OldData A old c u) :
    ((B.refine P).kummer e eqχ).coeff c u = (B.kummer e eqχ).coeff c u := by
  let K := B.kummer e eqχ
  let K' := (B.refine P).kummer e eqχ
  have split := (K.split_iff c u ho (K.coeff c u)).mpr rfl
  symm
  apply (K'.split_iff c u ((old_iff P c u).mpr ho) _).mp
  intro v
  obtain ⟨hp,hχ,hi⟩ := split v
  exact ⟨fun g => hp ((P v).forget g),fun g => hχ ((P v).forget g),
    fun i j _ h => hi i j _ ((P v).forget_inert h)⟩

theorem other_prepare (ho : OldData A old c u) {t : R} (half : t + t = 1) :
    ((B.refine P).kummer e eqχ).prepare c u half = (B.kummer e eqχ).prepare c u half := by
  unfold Kummer.prepare
  rw [B.other_coeff P (c.symmetrize half) e eqχ u ho]
  rfl

end Family
end Selmer.KummerAction

#print axioms Selmer.KummerAction.Site.exact_order
#print axioms Selmer.KummerAction.Site.reduce_q
#print axioms Selmer.KummerAction.MarkedRoot.uniformizer
#print axioms Selmer.KummerAction.MarkedRoots.pair
#print axioms Selmer.KummerAction.MarkedRoots.apart
#print axioms Selmer.KummerAction.old_iff
#print axioms Selmer.KummerAction.Family.other_prepare
