import Selmer.ScalarRealization
import Selmer.KummerActionOld
import Selmer.Reciprocity

/-!
# Arithmetic Frobenius and the marked local invariant

Compute y cup κ(q) on a marked finite local quotient and then inflate
it to the cochains defining the scalar trace. The exponent lift and
the carry are constructed from y. The inputs on the multiplicative side
are invariance under coboundaries, the valuation formula for unramified
cyclic algebras and compatibility on cocycles with the scalar trace.
No local invariant on a Kummer cup is prescribed.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.MarkedCarry
open Boundary Inflation KummerAction CochainLift Filter Reciprocity

variable {k F Γ Λ S : Type*} [Field k] [Field F] [Group Γ] [Group Λ]
  {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S} {H : Sites Λ S}
  {v : S} {q : ℕ} {N : Λ → Filter Λ} {O : ∀ w, H.D w → Filter (H.D w)}

/-- The least nonnegative lift to the integers. -/
def digit (D : Roots k F) (x : k) : ℕ := (D.rep x).choose % D.p

theorem digit_lt (D : Roots k F) (x : k) : digit D x < D.p :=
  Nat.mod_lt _ D.pos

theorem digit_cast (D : Roots k F) (x : k) : (digit D x : k) = x := by
  have h := congrArg (fun n : ℕ => (n : k)) (Nat.mod_add_div (D.rep x).choose D.p)
  simp only [Nat.cast_add, Nat.cast_mul, (D.char D.p).mpr (dvd_refl _),
    zero_mul,add_zero] at h
  exact h.trans (D.rep x).choose_spec

private theorem congr (D : Roots k F) {a b : ℕ} (h : (a : k) = b) :
    Nat.ModEq D.p a b := by
  rcases Nat.le_total a b with le|le
  · exact (Nat.modEq_iff_dvd' le).mpr ((D.char _).mp (by rw [Nat.cast_sub le,h,sub_self]))
  · exact ((Nat.modEq_iff_dvd' le).mpr ((D.char _).mp (by rw [Nat.cast_sub le,h,sub_self]))).symm

theorem digit_zero (D : Roots k F) : digit D 0 = 0 :=
  (congr D ((digit_cast D 0).trans Nat.cast_zero.symm)).eq_of_lt_of_lt (digit_lt _ _) D.pos

theorem digit_one (D : Roots k F) : digit D 1 = 1 :=
  (congr D ((digit_cast D 1).trans Nat.cast_one.symm)).eq_of_lt_of_lt (digit_lt _ _) D.gt_one

theorem digit_add (D : Roots k F) (x y : k) :
    digit D (x+y) = (digit D x + digit D y) % D.p := by
  have h := congr D (show (digit D (x+y) : k) = ↑(digit D x + digit D y) by
    rw [Nat.cast_add,digit_cast,digit_cast,digit_cast])
  exact (Nat.mod_eq_of_lt (digit_lt D (x+y))).symm.trans h

/-- The explicit lift of the unramified additive character. -/
def lift (D : Roots k F) (y : Generator A k v) (g : A.D v) : ℕ := digit D (y.y g)

def carry (D : Roots k F) (y : Generator A k v) (g h : A.D v) : ℕ :=
  (lift D y g + lift D y h) / D.p

theorem lift_mul (D : Roots k F) (y : Generator A k v) (g h : A.D v) :
    lift D y (g*h) = (lift D y g + lift D y h) % D.p := by
  rw [lift,y.add,digit_add]
  rfl

theorem carry_eq (D : Roots k F) (y : Generator A k v) (g h : A.D v) :
    lift D y g + lift D y h = D.p * carry D y g h + lift D y (g*h) := by
  rw [carry,lift_mul,Nat.div_add_mod]

theorem lift_inert (D : Roots k F) (y : Generator A k v) (g : A.D v)
    (hg : g ∈ A.inertia v) : lift D y g = 0 := by
  rw [lift,y.inert g hg,digit_zero]

theorem lift_fr (D : Roots k F) (y : Generator A k v) : lift D y (A.fr v) = 1 := by
  rw [lift,y.fr,digit_one]

/-- Multiplicative action on the units in the given field. -/
def action (L : Γ →* (F →+* F)) (A : Sites Γ S) (v : S) :
    A.D v →* Monoid.End Fˣ where
  toFun g := Units.map (L (A.loc v g)).toMonoidHom
  map_one' := by
    apply MonoidHom.ext
    intro u
    apply Units.ext
    change L (A.loc v 1) u.val = u.val
    rw [map_one,map_one]
    rfl
  map_mul' g h := by
    apply MonoidHom.ext
    intro u
    apply Units.ext
    change L (A.loc v (g*h)) u.val = L (A.loc v g) (L (A.loc v h) u.val)
    rw [map_mul,Roots.comp_apply]

def zeta (D : Roots k F) (x : k) : Fˣ := Units.mk0 _ (D.nonzero x)
def root (X : Radical D q) : Fˣ := Units.mk0 _ X.nonzero

theorem root_power (X : Radical D q) : root X ^ D.p = Units.mk0 (q : F) X.hn := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact X.power

theorem fixed (L : Γ →* (F →+* F)) (A : Sites Γ S) (v : S) (X : Radical D q) (g : A.D v) :
    action L A v g (root X ^ D.p) = root X ^ D.p := by
  rw [root_power]
  exact Units.ext (map_natCast (L (A.loc v g)) q)

def multiplicativeCycle {G : Type*} [Group G] (M : G →* Monoid.End Fˣ)
    (z : G → G → Fˣ) : Prop :=
  ∀ g h i, M g (z h i) * z g (h*i) = z (g*h) i * z g h

theorem zeta_cycle {z : A.D v → A.D v → k}
    (hz : d₂ ((D.χ L).comp (A.loc v)) z = 0) :
    multiplicativeCycle (action L A v) (fun g h => zeta D (z g h)) := by
  intro g h i
  apply Units.ext
  change (L (A.loc v g) (D.ζ (z h i))) * D.ζ (z g (h*i)) =
    D.ζ (z (g*h) i) * D.ζ (z g h)
  rw [← D.action,← D.add,← D.add]
  apply congrArg D.ζ
  have e : D.χ L (A.loc v g) * z h i - z (g*h) i + z g (h*i) - z g h = 0 :=
    congrFun (congrFun (congrFun hz g) h) i
  apply sub_eq_zero.mp
  convert e using 1
  abel


/-- The order of the factors is y first, Kummer class second. -/
def cup (L : Γ →* (F →+* F)) (X : Radical D q) (y : Generator A k v)
    (g h : A.D v) : k :=
  y.y g * X.exponent L (A.loc v h)

theorem cup_cycle (U : Site D L A v q) (X : Radical D q) (y : Generator A k v) :
    d₂ ((D.χ L).comp (A.loc v)) (cup L X y) = 0 := by
  funext g h i
  simp only [d₂,cup,MonoidHom.comp_apply,U.trivial,y.add,map_mul,X.crossed,Pi.zero_apply]
  ring

/-- The additive local cup has the multiplicative symbol occurring in
the carry identity as its image under the chosen roots of unity. -/
theorem cup_symbol (U : Site D L A v q) (X : Radical D q) (y : Generator A k v) :
    (fun g h => zeta D (cup L X y g h)) =
      symbol (action L A v) (root X) (lift D y) := by
  funext g h
  apply Units.ext
  change D.ζ (y.y g * X.exponent L (A.loc v h)) =
    ((action L A v g (action L A v h (root X) / root X)) ^ lift D y g).val
  rw [Units.val_pow_eq_pow_val]
  change _ = (L (A.loc v g) ((action L A v h (root X) / root X).val)) ^ lift D y g
  rw [Units.val_div_eq_div_val]
  change _ = (L (A.loc v g) (L (A.loc v h) X.α / X.α)) ^ lift D y g
  rw [← X.action,← D.action,U.trivial,one_mul,← D.mul_nat,lift,digit_cast,mul_comm]

variable [Fintype S]

/-- Arithmetic normalization at the local site. The compatibility law
involves only additive cycles, and the coboundary rule only multiplicative
cycles. The valuation formula applies to arbitrary fixed elements and
arbitrary unramified cyclic characters in nonnegative coordinates. -/
structure Invariant (D : Roots k F) (L : Γ →* (F →+* F)) (A : Sites Γ S)
    (v : S) (s : Square H A)
    (T : ScalarRealization.Data H ((D.χ L).comp s.π) N O) where
  val : Fˣ → ℤ
  inv : (A.D v → A.D v → Fˣ) → k
  classes : ∀ z, multiplicativeCycle (action L A v) z → ∀ b,
    inv (fun g h => z g h * coboundary (action L A v) b g h) = inv z
  norm : ∀ a : Fˣ, (∀ g, action L A v g a = a) → ∀ n : A.D v → ℕ,
    (∀ g, n g < D.p) →
    (∀ g h, n (g*h) = (n g + n h) % D.p) →
    (∀ g ∈ A.inertia v, n g = 0) →
    inv (fun g h => a ^ ((n g + n h) / D.p)) = (val a : k) * (n (A.fr v) : k)
  compatible : ∀ z, d₂ ((D.χ L).comp (A.loc v)) z = 0 →
    T.inv v (fun g h => z (s.r v g) (s.r v h)) = inv (fun g h => zeta D (z g h))

/-- Local valuation formula for a Kummer class cupped on the left
by the normalized unramified character. -/
theorem valuation (U : Site D L A v q) (X : Radical D q) (y : Generator A k v)
    (s : Square H A) (T : ScalarRealization.Data H ((D.χ L).comp s.π) N O)
    (B : Invariant D L A v s T) :
    T.inv v (fun g h => y.y (s.r v g) * X.exponent L (A.loc v (s.r v h))) =
      (B.val (Units.mk0 (q : F) X.hn) : k) := by
  have cycle := zeta_cycle (cup_cycle U X y)
  rw [cup_symbol U X y] at cycle
  change T.inv v (fun g h => cup L X y (s.r v g) (s.r v h)) = _
  rw [B.compatible _ (cup_cycle U X y),cup_symbol U X y,
    ← B.classes _ cycle (fun x => (action L A v x (root X)) ^ lift D y x),
    symbol_carry _ _ _ (fixed L A v X) _ (carry_eq D y)]
  have he := B.norm _ (fixed L A v X) (lift D y) (fun _ => digit_lt _ _)
    (lift_mul D y) (lift_inert D y)
  rw [lift_fr,Nat.cast_one,mul_one] at he
  rw [← root_power X]
  exact he

theorem value (U : Site D L A v q) (X : Radical D q) (y : Generator A k v)
    (s : Square H A) (T : ScalarRealization.Data H ((D.χ L).comp s.π) N O)
    (B : Invariant D L A v s T) (uniform : B.val (Units.mk0 (q : F) X.hn) = 1) :
    T.inv v (fun g h => y.y (s.r v g) * X.exponent L (A.loc v (s.r v h))) = 1 := by
  rw [valuation U X y s T B,uniform,Int.cast_one]

end Selmer.MarkedCarry

#print axioms Selmer.MarkedCarry.carry_eq
#print axioms Selmer.MarkedCarry.zeta_cycle
#print axioms Selmer.MarkedCarry.cup_cycle
#print axioms Selmer.MarkedCarry.cup_symbol
#print axioms Selmer.MarkedCarry.valuation
#print axioms Selmer.MarkedCarry.value

