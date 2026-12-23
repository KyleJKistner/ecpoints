import MRField.Release.Selmer.Primitive
import MRField.Release.Selmer.Bar
import Mathlib.Tactic.LinearCombination

/-!
# Local positive cups at active places

Integral one-cocycles killed in cohomology by a nonzero scalar give
scalar cup primitives by torsion-freeness of local H². Exactness on
a finite extension also suffices by an explicit transfer computation.
We keep admissibility predicates for continuous integral cochains.
After reduction the target cochains are locally constant for the
given neighbourhood filters. All groups here may be infinite.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Active
open Primitive Bar Filter

variable {D A V : Type*} [Group D] [CommRing A]

/-- In the application Good₁ and Good₂ are continuity on the original
local group, with the integral coefficient topology. -/
structure Tate (χ : D →* A) where
  Good₁ : (D → A) → Prop
  Good₂ : (D → D → A) → Prop
  torsion_free : ∀ z, Good₂ z → s2 χ z = 0 → ∀ a : A, a ≠ 0 →
    ∀ b : D → A, Good₁ b → s1 χ b = a • z →
    ∃ c : D → A, Good₁ c ∧ s1 χ c = z

section Integral
variable [StarRing A] [AddCommGroup V] [Module A V]
  {f : Translation.Form A V} {L : D →* Module.End A V} {χ : D →* A}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (T : Tate χ)
include sim

theorem cup_closed {x y : D → V} (hx : d1 L x = 0) (hy : d1 L y = 0) :
    s2 χ (cup11 f L x y) = 0 := by
  rw [leibniz11 f L χ sim, hx, hy]
  funext g h k
  simp [cup21, cup12]

/-- The integral cocycles x = dz/a include dz/π at an active prime and
the longer torsion generators dz/πᵗ. -/
theorem left_torsion {x y : D → V} (hx : d1 L x = 0) (hy : d1 L y = 0)
    {z : V} {a : A} (ha : a ≠ 0) (dz : d0 L z = a • x)
    (closed : T.Good₂ (cup11 f L x y)) (cont : T.Good₁ (cup01 f L z y)) :
    ∃ b : D → A, T.Good₁ b ∧ s1 χ b = cup11 f L x y := by
  refine T.torsion_free _ closed (cup_closed sim hx hy) a ha _ cont ?_
  rw [leibniz01 f L χ sim, dz, hy]
  funext g h
  simp [cup11, cup02, f.smul]

/-- Scalar multiplication on the right contributes the conjugate. -/
theorem right_torsion {x y : D → V} (hx : d1 L x = 0) (hy : d1 L y = 0)
    {z : V} {a : A} (ha : a ≠ 0) (dz : d0 L z = a • y)
    (closed : T.Good₂ (cup11 f L x y)) (cont : T.Good₁ (cup10 f L x z)) :
    ∃ b : D → A, T.Good₁ b ∧ s1 χ b = cup11 f L x y := by
  have h : -star a ≠ 0 := by simpa using ha
  refine T.torsion_free _ closed (cup_closed sim hx hy) _ h _ cont ?_
  rw [leibniz10 f L χ sim, dz, hx]
  funext g l
  simp [cup11, cup20, f.smul_right]

end Integral

section Descent
variable {I : Type*}

/-- Left translation on a finite coset space with chosen representatives.
In applications the subgroup cuts out the local field splitting the twist.
We require only the factorization and not transitivity. -/
structure Chart (H : Subgroup D) (I : Type*) where
  move : D →* Equiv.Perm I
  rep : I → D
  inside : ∀ g i, (rep (move g i))⁻¹ * g * rep i ∈ H

namespace Chart
variable {H : Subgroup D} (X : Chart H I) (χ : D →* A)
  (c : D → D → A) (b : D → A)

def cut (g : D) (i : I) := (X.rep (X.move g i))⁻¹ * g * X.rep i

theorem act (g : D) (i : I) :
    g * X.rep i = X.rep (X.move g i) * X.cut g i := by
  rw [cut, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

theorem cut_mul (g h : D) (i : I) :
    X.cut (g*h) i = X.cut g (X.move h i) * X.cut h i := by
  apply mul_left_cancel (a := X.rep (X.move (g*h) i))
  rw [← X.act, mul_assoc, X.act h i, ← mul_assoc, X.act g,
    map_mul, Equiv.Perm.mul_apply, mul_assoc]

def correcting (i : I) (g : D) :=
  c g (X.rep i) + χ (X.rep (X.move g i)) * b (X.cut g i) -
    c (X.rep (X.move g i)) (X.cut g i)

theorem correcting_step (hc : s2 χ c = 0)
    (hb : ∀ a ∈ H, ∀ d ∈ H, s1 χ b a d = c a d) (i : I) (g h : D) :
    χ g * X.correcting χ c b i h - X.correcting χ c b i (g*h) +
       X.correcting χ c b (X.move h i) g = c g h := by
  have cycle (x y z : D) :
      c x y + c (x*y) z = χ x * c y z + c x (y*z) := by
    have eq := congrFun (congrFun (congrFun hc x) y) z
    simp only [s2, Boundary.d₂, Pi.zero_apply] at eq
    linear_combination -eq
  have h1 := cycle g h (X.rep i)
  have h2 := cycle g (X.rep (X.move h i)) (X.cut h i)
  have h3 := cycle (X.rep (X.move g (X.move h i))) (X.cut g (X.move h i)) (X.cut h i)
  have h4 := hb (X.cut g (X.move h i)) (X.inside _ _) (X.cut h i) (X.inside _ _)
  have h5 := congrArg χ (X.act g (X.move h i))
  rw [map_mul, map_mul] at h5
  rw [X.act h i] at h1
  rw [X.act g] at h2
  simp only [s1] at h4
  simp only [correcting, X.cut_mul, map_mul, Equiv.Perm.mul_apply]
  linear_combination -h1 + h2 - h3 + χ (X.rep (X.move g (X.move h i))) * h4 +
    b (X.cut h i) * h5


variable [Fintype I]

def transfer (g : D) := ∑ i, X.correcting χ c b i g

theorem transfer_d (hc : s2 χ c = 0)
    (hb : ∀ a ∈ H, ∀ d ∈ H, s1 χ b a d = c a d) :
    s1 χ (X.transfer χ c b) = (Fintype.card I : A) • c := by
  funext g h
  have sum : ∑ i, X.correcting χ c b (X.move h i) g =
      ∑ i, X.correcting χ c b i g :=
    Equiv.sum_comp (X.move h) (fun i => X.correcting χ c b i g)
  simp only [s1, transfer, Pi.smul_apply, smul_eq_mul]
  rw [← sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp only [X.correcting_step χ c b hc hb, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- The index may be divisible by p. This is applied before any finite
coefficient reduction, in the torsion-free integral H². -/
theorem descend (T : Tate χ) (hindex : (Fintype.card I : A) ≠ 0)
    (hc : s2 χ c = 0) (cont : T.Good₂ c)
    (hb : ∀ a ∈ H, ∀ d ∈ H, s1 χ b a d = c a d)
    (ct : T.Good₁ (X.transfer χ c b)) :
    ∃ a : D → A, T.Good₁ a ∧ s1 χ a = c :=
  T.torsion_free _ cont hc _ hindex _ ct (X.transfer_d χ c b hc hb)

end Chart
end Descent


section Extension
variable {R W K : Type*} [CommRing R] [StarRing R]
    [AddCommGroup W] [Module R W] [Fintype K]

/-- Exactness on all pairs of functions on the local group. -/
def Exact (M : D → Filter D) (f : Translation.Form R W) (L : D →* Module.End R W)
    (χ : D →* R) (x : K → D → W) :=
  ∀ i j, ∃ b : D → R, LC₁ M b ∧ s1 χ b = cup11 f L (x i) (x j)

omit [Group D] [StarRing R] in
private theorem lc_sum {M : D → Filter D} (b : K → D → R) (h : ∀ i, LC₁ M (b i)) :
    LC₁ M (fun g => ∑ i, b i g) := by
  classical
  intro g
  have aux (s : Finset K) : ∀ᶠ h in M g, ∀ l ∈ s, b l h = b l g := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      exact ((h i g).and ih).mono fun x e => by simpa using e
  exact (aux Finset.univ).mono fun _ e => Finset.sum_congr rfl e

variable (f : Translation.Form R W) (L : D →* Module.End R W) (χ : D →* R)

omit [Group D] in
theorem sum_left (x : K → W) (y : W) :
    f.pair (∑ i, x i) y = ∑ i, f.pair (x i) y := by
  let l := AddMonoidHom.mk' (fun z => f.pair z y) (fun _ _ => f.add _ _ _)
  exact map_sum l x Finset.univ

omit [Group D] in
theorem sum_right (x : W) (y : K → W) :
    f.pair x (∑ i, y i) = ∑ i, f.pair x (y i) := by
  let l := AddMonoidHom.mk' (f.pair x) (fun _ _ => add_right f _ _ _)
  exact map_sum l y Finset.univ

def mix {ι : Type*} (x : K → D → W) (a : ι → K → R) (i : ι) (g : D) :=
  ∑ l, a i l • x l g

theorem cup_mix {ι : Type*} (x : K → D → W) (a : ι → K → R) (i j : ι) (g h : D) :
    cup11 f L (mix x a i) (mix x a j) g h =
      ∑ l, ∑ t, (a i l * star (a j t)) * cup11 f L (x l) (x t) g h := by
  rw [cup11, mix, mix, sum_left]
  simp only [cup11, map_sum, sum_right, f.smul, map_smul, f.smul_right, Finset.mul_sum, mul_assoc]

def mixPrimitive {ι : Type*} (b : K → K → D → R) (a : ι → K → R) (i j : ι) (g : D) :=
  ∑ l, ∑ t, (a i l * star (a j t)) * b l t g

theorem mix_d {ι : Type*} (b : K → K → D → R) (a : ι → K → R)
    (i j : ι) (g h : D) :
    s1 χ (mixPrimitive b a i j) g h =
      ∑ l, ∑ t, (a i l * star (a j t)) * s1 χ (b l t) g h := by
  simp only [s1, mixPrimitive, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro l
  apply Fintype.sum_congr
  intro t
  ring_nf


variable {f L χ} {M : D → Filter D}

theorem Exact.extend {x : K → D → W} {ι : Type*} (hx : Exact M f L χ x)
    (a : ι → K → R) : Exact M f L χ (mix x a) := by
  choose b hb db using hx
  intro i j
  refine ⟨mixPrimitive b a i j, ?_, ?_⟩
  · apply lc_sum
    intro l
    apply lc_sum
    intro t g
    exact (hb l t g).mono (fun h e => congrArg (fun z => a i l * star (a j t) * z) e)
  · funext g h
    rw [mix_d, cup_mix]
    simp only [db]

variable [StarRing A] [AddCommGroup V] [Module A V]
  {F : Translation.Form A V} {P : D →* Module.End A V} {σ : D →* A}

/-- An equivariant map of coefficient modules respecting the scalar
cup product. It can be reduction followed by scalar extension. -/
structure Reduction (F : Translation.Form A V) (P : D →* Module.End A V)
    (σ : D →* A) (f : Translation.Form R W) (L : D →* Module.End R W) (χ : D →* R) where
  r : A →+* R
  w : V → W
  action : ∀ g a, w (P g a) = L g (w a)
  char : ∀ g, r (σ g) = χ g
  pair : ∀ a b, r (F.pair a b) = f.pair (w a) (w b)

namespace Reduction
variable (J : Reduction F P σ f L χ) (T : Tate σ)

omit [Fintype K] in
theorem reduced (cont : ∀ b, T.Good₁ b → LC₁ M (fun g => J.r (b g)))
    {x : K → D → V}
    (exactO : ∀ l t, ∃ b, T.Good₁ b ∧ s1 σ b = cup11 F P (x l) (x t)) :
    Exact M f L χ (fun l g => J.w (x l g)) := by
  intro i j
  obtain ⟨b,hb,db⟩ := exactO i j
  refine ⟨fun g => J.r (b g), cont b hb, ?_⟩
  funext g h
  have h0 := congrArg J.r (congrFun (congrFun db g) h)
  simpa only [s1, cup11, map_add, map_sub, map_mul, J.char, J.pair, J.action] using h0

theorem active {ι : Type*}
    (sim : ∀ g x y, F.pair (P g x) (P g y) = σ g * F.pair x y)
    (cont : ∀ b, T.Good₁ b → LC₁ M (fun g => J.r (b g)))
    (x : K → D → V) (z : K → V) (a : K → A)
    (ha : ∀ l, a l ≠ 0) (dz : ∀ l, d0 P (z l) = a l • x l)
    (cycle : ∀ l, d1 P (x l) = 0)
    (hcup : ∀ l t, T.Good₂ (cup11 F P (x l) (x t)))
    (hprod : ∀ l t, T.Good₁ (cup01 F P (z l) (x t)))
    (b : ι → K → R) :
    Exact M f L χ (mix (fun l g => J.w (x l g)) b) := by
  apply Exact.extend
  apply J.reduced T cont
  exact fun l t => left_torsion sim T (cycle l) (cycle t) (ha l)
    (dz l) (hcup l t) (hprod l t)
end Reduction
end Extension


section Residual
variable {W R K : Type*} [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  (f : Translation.Form R W) (L : D →* Module.End R W)
  (χ : D →* R) (M : D → Filter D)

/-- At a cyclic active place, the residual scalar twist is read by
an additive character. Its values are in the involution-fixed ring. -/
structure Character (M : D → Filter D) (R : Type*) [CommRing R] [StarRing R] where
  η : D → R
  add : ∀ g h, η (g*h) = η g + η h
  fixed : ∀ g, star (η g) = η g
  cont : LC₁ M η

namespace Character
variable {M} (e : Character M R)

def pure (v : W) (g : D) := e.η g • v

def adjusted (v w : W) (g : D) := e.pure v g + d0 L w g

/-- An explicit scalar primitive, including the correction for changing
the lifts of the invariant vectors. -/
def primitive (t : R) (v w v' w' : W) (g : D) :=
  -(t * (e.η g)^2 * f.pair v v') +
    f.pair w (e.adjusted L v' w' g) - f.pair (e.pure v g) (L g w')

theorem pure_closed {v : W} (inv : ∀ g, L g v = v) :
    d1 L (e.pure v) = 0 := by
  funext g h
  simp only [d1, pure, map_smul, inv, e.add, add_smul, Pi.zero_apply]
  abel

theorem adjusted_closed {v : W} (inv : ∀ g, L g v = v) (w : W) :
    d1 L (e.adjusted L v w) = 0 := by
  funext g h
  simp only [d1, adjusted, pure, d0, e.add, add_smul, map_add,
    map_smul, map_sub, map_mul, Module.End.mul_apply, inv, Pi.zero_apply]
  abel

theorem cont_primitive (lc : LC₁ M L) (t : R) (v w v' w' : W) :
    LC₁ M (e.primitive f L t v w v' w') := by
  intro g
  exact ((e.cont g).and (lc g)).mono fun h q => by
    simp only [primitive, adjusted, pure, d0, q.1, q.2]

theorem pure_cup (trivial : ∀ g, χ g = 1)
    {t : R} (half : t+t = 1) (v : W) {v' : W} (inv : ∀ g, L g v' = v') :
    s1 χ (fun g => -(t * (e.η g)^2 * f.pair v v')) =
      cup11 f L (e.pure v) (e.pure v') := by
  funext g h
  simp only [s1, cup11, e.add, trivial, pure, map_smul, inv, f.smul,
    f.smul_right, e.fixed]
  linear_combination (e.η g * e.η h * f.pair v v') * half


theorem d_primitive (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (trivial : ∀ g, χ g = 1) {t : R} (half : t+t = 1)
    {v v' : W} (inv : ∀ g, L g v = v) (inv' : ∀ g, L g v' = v') (w w' : W) :
    s1 χ (e.primitive f L t v w v' w') =
      cup11 f L (e.adjusted L v w) (e.adjusted L v' w') := by
  have h1 := leibniz01 f L χ sim w (e.adjusted L v' w')
  rw [e.adjusted_closed L inv' w'] at h1
  have h2 := leibniz10 f L χ sim (e.pure v) w'
  rw [e.pure_closed L inv] at h2
  have h0 := e.pure_cup f L χ trivial half v inv'
  funext g h
  have H1 := congrFun (congrFun h1 g) h
  have H2 := congrFun (congrFun h2 g) h
  have H0 := congrFun (congrFun h0 g) h
  simp only [s1, primitive, cup11, cup01, cup10, cup02, cup20, Pi.zero_apply,
    Pi.sub_apply, Pi.add_apply, f.zero_left, f.zero_right, adjusted,
    f.add, map_add, add_right] at H1 H2 H0 ⊢
  linear_combination H0 + H1 - H2

theorem exact (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (trivial : ∀ g, χ g = 1) (lc : LC₁ M L) {t : R} (half : t+t = 1)
    {v : K → W} (inv : ∀ i g, L g (v i) = v i) (w : K → W) :
    Exact M f L χ (fun i => e.adjusted L (v i) (w i)) :=
  fun i j => ⟨_, e.cont_primitive f L lc t (v i) (w i) (v j) (w j),
    e.d_primitive f L χ sim trivial half (inv i) (inv j) _ _⟩

end Character
end Residual


section Division
variable {K R W : Type*} [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module A V] {M : D → Filter D}
  {P : D →* Module.End A V} {L : D →* Module.End R W}

/-- The displayed quotient is a cocycle by regularity of the scalar. -/
theorem cocycle_of_division {x : D → V} {z : V} {a : A}
    (regular : Function.Injective (fun v : V => a • v)) (dz : d0 P z = a • x) :
    d1 P x = 0 := by
  have h := d1_d0 P z
  rw [dz] at h
  funext g l
  apply regular
  simpa only [d1, Pi.zero_apply, Pi.smul_apply, map_smul, smul_zero,
    smul_add, smul_sub] using congrFun (congrFun h g) l

/-- Reduction of the twist P g = ξ(g) U g with ξ(g) = 1 + π λ(g).
In the usual convention ξ = ζ^(-χ), so the reduced λ equals -χ.
The untwisted lift z is fixed modulo π². The lift z + πw is arbitrary. -/
structure Twist (P : D →* Module.End A V) (L : D →* Module.End R W)
    (M : D → Filter D) where
  π : A
  U : D →* Module.End A V
  ξ : D →* A
  slope : D → A
  expand : ∀ g, ξ g = 1 + π * slope g
  factor : ∀ g v, P g v = ξ g • U g v
  cancel : Function.Injective (fun a : A => π * a)
  regular : Function.Injective (fun v : V => π • v)
  r : A →+* R
  kill : r π = 0
  red : V →+ W
  scalar : ∀ a v, red (a • v) = r a • red v
  equiv : ∀ g v, red (P g v) = L g (red v)
  fixed : ∀ g, star (r (slope g)) = r (slope g)
  cont : LC₁ M (fun g => r (slope g))

namespace Twist
variable (J : Twist P L M)

theorem slope_mul (g h : D) :
    J.slope (g*h) = J.slope g + J.slope h + J.π * J.slope g * J.slope h := by
  apply J.cancel
  have h0 := map_mul J.ξ g h
  simp only [J.expand] at h0
  linear_combination h0

def character : Character M R where
  η := fun g => J.r (J.slope g)
  add := by intro g h; simp [J.slope_mul, J.kill]
  fixed := J.fixed
  cont := J.cont

theorem expansion {z : V} {g : D} {v : V} (hU : J.U g z = z + (J.π^2) • v) :
    P g z = z + J.π • (J.slope g • z + (J.ξ g * J.π) • v) := by
  rw [J.factor, hU, smul_add, J.expand, add_smul, one_smul, smul_add,
    ← mul_smul, ← mul_smul, ← mul_smul, add_assoc]
  congr 2
  ring_nf

theorem invariant {z : V} (hU : ∀ g, ∃ v : V, J.U g z = z + (J.π^2) • v)
    (g : D) : L g (J.red z) = J.red z := by
  obtain ⟨v,hv⟩ := hU g
  rw [← J.equiv, J.expansion hv, map_add, J.scalar, J.kill, zero_smul, add_zero]


theorem project_divided {z w : V} {x : D → V}
    (hU : ∀ g, ∃ v : V, J.U g z = z + (J.π^2) • v)
    (dz : d0 P (z + J.π • w) = J.π • x) (g : D) :
    J.red (x g) = J.character.adjusted L (J.red z) (J.red w) g := by
  obtain ⟨v,hv⟩ := hU g
  have h : x g = J.slope g • z + (J.ξ g * J.π) • v + (P g w - w) := by
    apply J.regular
    change (J.π • x : D → V) g = _
    rw [← dz, d0, map_add, J.expansion hv, map_smul]
    dsimp only
    simp only [smul_add, smul_sub]
    abel
  rw [h]
  simp only [map_add, map_sub, J.scalar, map_mul, J.kill, mul_zero, zero_smul,
    add_zero, J.equiv, Character.adjusted, Character.pure, character, d0]

/-- Direct residual and Artinian scalar-extension proof. The pairing
is needed only after reduction. There is no Tate input here. -/
theorem residual [Fintype K] {ι : Type*}
    (f : Translation.Form R W) (χ : D →* R)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (trivial : ∀ g, χ g = 1) (lc : LC₁ M L) {t : R} (half : t+t = 1)
    (z w : K → V) (x : K → D → V)
    (hU : ∀ i g, ∃ v : V, J.U g (z i) = z i + (J.π^2) • v)
    (dz : ∀ i, d0 P (z i + J.π • w i) = J.π • x i)
    (a : ι → K → R) :
    Exact M f L χ (mix (fun i g => J.red (x i g)) a) := by
  have eq : (fun i g => J.red (x i g)) =
      fun i => J.character.adjusted L (J.red (z i)) (J.red (w i)) := by
    funext i g
    exact J.project_divided (hU i) (dz i) g
  rw [eq]
  exact (J.character.exact f L χ sim trivial lc half
    (fun i => J.invariant (hU i)) (fun i => J.red (w i))).extend a

end Twist
end Division


section Global
variable {S Γ R W ι : Type*} [Group Γ] [CommRing R] [StarRing R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {N : Γ → Filter Γ} {sites : Places S Γ N} (c : Cycles f ι N)
  (F : ∀ v, c.Fibre (sites.loc v))

/-- At ordinary and zero places use the strict vanishing alternative.
At active places use Reduction.active or Twist.residual. -/
def Verified : Prop :=
  ∀ v,
    (∀ i j g h, f.pair ((F v).p g i) (c.L (sites.loc v g) ((F v).p h j)) = 0) ∨
    Exact (sites.M v) f (c.L.comp (sites.loc v)) (c.χ.comp (sites.loc v))
      (fun i g => (F v).p g i)

theorem positiveExact (h : Verified c F) : c.PositiveExact F := by
  intro v i j
  rcases h v with iso|act
  · refine ⟨0, fun _ => Eventually.of_forall fun _ => rfl, ?_⟩
    funext g l
    simp [d₁, iso]
  · exact act i j

theorem global_primitive (h : Verified c F) (inj : InjectiveH₂ sites c.χ)
    {t : R} (half : t+t = 1) :
    ∃ z : Frobenius.Cochain f Γ ι, z.L = c.L ∧ z.χ = c.χ ∧ z.x = c.x ∧ z.Symmetric ∧
      ∀ i j, LC₁ N (fun g => z.b g i j) :=
  c.exists_symmetric F (positiveExact c F h) inj half

end Global


section Witnesses
variable {R W ι : Type*} [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]

/-- Four local realizations. All reduction maps are fixed before taking
linear combinations. The input at a split place is orthogonality over
the field killing the twist, expressed on representatives there.
At a divided place arbitrary torsion lengths are allowed. -/
inductive LocalWitness (M : D → Filter D) (f : Translation.Form R W)
    (L : D →* Module.End R W) (χ : D →* R) : (ι → D → W) → Prop where
  | strict (x : ι → D → W)
      (orthogonal : ∀ i j g h, f.pair (x i g) (L g (x j h)) = 0) :
      LocalWitness M f L χ x
  | divided {O V K : Type} [CommRing O] [StarRing O] [AddCommGroup V]
      [Module O V] [Fintype K] {F : Translation.Form O V}
      {P : D →* Module.End O V} {σ : D →* O}
      (J : Reduction F P σ f L χ) (T : Tate σ)
      (sim : ∀ g x y, F.pair (P g x) (P g y) = σ g * F.pair x y)
      (cont : ∀ b, T.Good₁ b → LC₁ M (fun g => J.r (b g)))
      (x : K → D → V) (z : K → V) (a : K → O)
      (ha : ∀ l, a l ≠ 0) (reg : ∀ l, Function.Injective (fun v : V => a l • v))
      (dz : ∀ l, d0 P (z l) = a l • x l)
      (hcup : ∀ l t, T.Good₂ (cup11 F P (x l) (x t)))
      (hprod : ∀ l t, T.Good₁ (cup01 F P (z l) (x t)))
      (b : ι → K → R) :
      LocalWitness M f L χ (mix (fun l g => J.w (x l g)) b)
  | split {O V K I : Type} [CommRing O] [StarRing O] [AddCommGroup V]
      [Module O V] [Fintype K] [Fintype I] {F : Translation.Form O V}
      {P : D →* Module.End O V} {σ : D →* O}
      (J : Reduction F P σ f L χ) (T : Tate σ)
      (sim : ∀ g x y, F.pair (P g x) (P g y) = σ g * F.pair x y)
      (cont : ∀ b, T.Good₁ b → LC₁ M (fun g => J.r (b g)))
      (x : K → D → V) (hx : ∀ i, d1 P (x i) = 0)
      (hcup : ∀ i j, T.Good₂ (cup11 F P (x i) (x j)))
      (H : Subgroup D) (Y : Chart H I) (hindex : (Fintype.card I : O) ≠ 0)
      (a : K → K → D → O)
      (overH : ∀ i j g, g ∈ H → ∀ h ∈ H,
        s1 σ (a i j) g h = cup11 F P (x i) (x j) g h)
      (ct : ∀ i j, T.Good₁ (Y.transfer σ (cup11 F P (x i) (x j)) (a i j)))
      (b : ι → K → R) :
      LocalWitness M f L χ (mix (fun l g => J.w (x l g)) b)
  | elementary {O V K : Type} [CommRing O] [AddCommGroup V] [Module O V]
      [Fintype K] {P : D →* Module.End O V}
      (J : Twist P L M) (trivial : ∀ g, χ g = 1)
      (z w : K → V) (x : K → D → V)
      (hU : ∀ i g, ∃ v : V, J.U g (z i) = z i + (J.π^2) • v)
      (dz : ∀ i, d0 P (z i + J.π • w i) = J.π • x i)
      (b : ι → K → R) :
      LocalWitness M f L χ (mix (fun i g => J.red (x i g)) b)


theorem LocalWitness.exact {M : D → Filter D} {f : Translation.Form R W}
    {L : D →* Module.End R W} {χ : D →* R} {x : ι → D → W}
    (w : LocalWitness M f L χ x)
    (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
    (lc : LC₁ M L) {t : R} (half : t+t = 1) :
    Exact M f L χ x := by
  cases w with
  | strict x h =>
    intro i j
    refine ⟨0, fun _ => Eventually.of_forall fun _ => rfl, ?_⟩
    funext g l
    simp [s1, cup11, h]
  | divided J T s cont x z a ha reg dz hcup hprod b =>
    exact J.active T s cont x z a ha dz
      (fun i => cocycle_of_division (reg i) (dz i)) hcup hprod b
  | split J T s cont x hx hcup H Y hindex a overH ct b =>
    apply Exact.extend
    apply J.reduced T cont
    exact fun i j => Y.descend _ _ (a i j) T hindex (cup_closed s (hx i) (hx j))
      (hcup i j) (overH i j) (ct i j)
  | elementary J triv z w x hU dz b =>
    exact J.residual f χ sim triv lc half z w x hU dz b

variable {S Γ : Type*} [Group Γ] {f : Translation.Form R W}
  {N : Γ → Filter Γ} {sites : Places S Γ N} (c : Cycles f ι N)
  (F : ∀ v, c.Fibre (sites.loc v))

def Realized : Prop :=
  ∀ v, LocalWitness (sites.M v) f (c.L.comp (sites.loc v)) (c.χ.comp (sites.loc v))
    (fun i g => (F v).p g i)

theorem positive_of_local (data : Realized c F) {t : R} (half : t+t = 1) :
    c.PositiveExact F := by
  intro v
  have lc : LC₁ (sites.M v) (c.L.comp (sites.loc v)) :=
    fun g => (sites.cont v g).eventually (c.lc_L _)
  exact (data v).exact (fun g => c.sim (sites.loc v g)) lc half

theorem global_of_local (data : Realized c F) (inj : InjectiveH₂ sites c.χ)
    {t : R} (half : t+t = 1) :
    ∃ z : Frobenius.Cochain f Γ ι, z.L = c.L ∧ z.χ = c.χ ∧ z.x = c.x ∧ z.Symmetric ∧
      ∀ i j, LC₁ N (fun g => z.b g i j) :=
  c.exists_symmetric F (positive_of_local c F data half) inj half

end Witnesses
end Selmer.Active

#print axioms Selmer.Active.left_torsion
#print axioms Selmer.Active.right_torsion
#print axioms Selmer.Active.Chart.transfer_d
#print axioms Selmer.Active.Chart.descend
#print axioms Selmer.Active.Reduction.active
#print axioms Selmer.Active.cocycle_of_division
#print axioms Selmer.Active.Character.d_primitive
#print axioms Selmer.Active.Twist.project_divided
#print axioms Selmer.Active.Twist.residual
#print axioms Selmer.Active.positiveExact
#print axioms Selmer.Active.global_primitive
#print axioms Selmer.Active.LocalWitness.exact
#print axioms Selmer.Active.positive_of_local
#print axioms Selmer.Active.global_of_local

