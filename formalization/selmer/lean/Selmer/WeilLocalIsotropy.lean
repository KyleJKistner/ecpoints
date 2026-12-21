import Selmer.WeilLocalCoordinates
import Selmer.KummerControlShort

/-!
# Integral local isotropy for arbitrary reduction

The local input consists of a splitting quotient and its untwisted
finite Tate data, together with an injective integral scalar invariant
over the original field. No primitives on either group are part of this
input. Every integral Kummer representative gives the same conclusion
for every finite reduction of a positive two-term presentation.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.WeilLocal
open Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage

variable {R T G A : Type*} [CommRing R] [StarRing R] [AddCommGroup T] [Module R T]
  [Group G] [AddCommGroup A] {π : R} {L : G →* Module.End R T}
  {N : G → Filter G} {M : G →* AddMonoid.End A}
  {D : Subgroup G} {f : Translation.Form R T} {χ : G →* R}
  {W : Tower π L N M} {m : ℕ}

namespace Layer
variable (d : Layer W D f χ m)

theorem congr (i : d.K) {t u : T} (h : ∃ w, t - u = π ^ d.n • w) :
    d.coord i t = d.coord i u := by
  obtain ⟨w,hw⟩ := h
  rw [← sub_eq_zero,← map_sub,hw,d.killed]

include d in
/-- The cocycle identity replaces the action on the second argument
by a difference. This proves continuity using the coordinate comparison
without any supplementary topology on the space of endomorphisms. -/
theorem cup_continuous (mul : MulCont N) (x y : Z π L N) (g h : G) :
    ∃ U ∈ N g, ∃ V ∈ N h, ∀ a ∈ U, ∀ b ∈ V,
      π ^ m ∣ cup11 f L x.val y.val a b - cup11 f L x.val y.val g h := by
  obtain ⟨P,hP,Q,hQ,pq⟩ := mul g h _ (y.property.1 (g*h) d.n)
  refine ⟨_,inter_mem hP ((x.property.1 g d.n).and (y.property.1 g d.n)),Q,hQ,?_⟩
  intro a ha b hb
  have diff (s t : G) : L s (y.val t) = y.val (s*t) - y.val s := by
    have dy : d1 L y.val = 0 := y.property.2
    have e : L s (y.val t) - y.val (s*t) + y.val s = 0 := congrFun (congrFun dy s) t
    rw [eq_sub_iff_add_eq]
    exact sub_eq_zero.mp (by rw [show L s (y.val t) + y.val s - y.val (s*t) =
      L s (y.val t) - y.val (s*t) + y.val s from by abel,e])
  apply d.ker
  rw [map_sub,sub_eq_zero,cup11,cup11,d.pair,d.pair,diff,diff]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  rw [d.congr i ha.2.1,map_sub,map_sub,d.congr j ha.2.2,d.congr j (pq a ha.1 b hb)]

end Layer

/-- The quotient can be the finite image of the local character, so
no choice of coset representatives is required in the hypotheses. -/
structure Data (W : Tower π L N M) (f : Translation.Form R T) (χ : G →* R) where
  base : Base π χ N
  nz : π ≠ 0
  nonunit : ¬ IsUnit π
  sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y
  inv : H₂ π χ N →ₗ[R] R
  inj : Function.Injective inv
  I : Type*
  [groupI : Group I]
  [finiteI : Fintype I]
  quotient : G →* I
  onto : Function.Surjective quotient
  continuous : LC₁ N quotient
  layers : ∀ m, Layer W quotient.ker f χ m

attribute [instance] Data.groupI Data.finiteI

namespace Data
variable (s : Data W f χ)

def cup (x y : Z π L N) : cycles₂ π χ N :=
  ⟨cup11 f L x.val y.val,
    fun g h m => (s.layers m).cup_continuous s.base.mul x y g h,
    Active.cup_closed s.sim x.property.2 y.property.2⟩

variable [IsDomain R] [CharZero R] [WfDvdMonoid R]

include s in
/-- Any two integral Kummer classes have a continuous integral scalar
cup primitive, even if the splitting degree is divisible by p. -/
theorem primitive (x y : Z π L N)
    (hx : ∀ n, Principal M (W.t n ∘ x.val))
    (hy : ∀ n, Principal M (W.t n ∘ y.val)) :
    ∃ c ∈ adic π N, s1 χ c = cup11 f L x.val y.val := by
  have nz : (Fintype.card s.I : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine descend s.nonunit s.inv s.inj (s.cup x y) nz ?_
  intro m
  let d := s.layers m
  obtain ⟨l,hl⟩ := d.kill
  obtain ⟨b,hb,db⟩ := d.primitive x y (hx d.n) (hy d.n)
  exact transfer_divisible s.base (cosets s.quotient s.onto)
    (move_lc _ _ s.continuous) s.nz m (s.cup x y) d.ρ d.onto hl d.ker hb db

variable {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {P : Submodule R (H π L N)} {K : Lattice π L N} {F : Presentation P X Y}
  (integral : ∀ z : Z π L N, (B π L N).mkQ z ∈ P ↔ ∀ n, Principal M (W.t n ∘ z.val))
  (U : F.Lift K)

include s integral in
theorem generators (x y : Y) :
    ∃ c ∈ adic π N, s1 χ c = cup11 f L (U.b x).val (U.b y).val := by
  have e (u : Y) : ∀ n, Principal M (W.t n ∘ (U.b u).val) :=
    (integral _).mp (by rw [U.represents]; exact (F.gen u).property)
  exact s.primitive _ _ (e x) (e y)

variable {S V : Type*} [CommRing S] [StarRing S] [AddCommGroup V] [Module S V]
  {L' : G →* Module.End S V} {f' : Translation.Form S V} {χ' : G →* S}
  (Q : Level π m L L')

include s integral in
/-- The actual mixed ring is allowed as the finite coefficient ring.
The output includes positive exactness after scalar truncation. -/
theorem good (kill : Q.ρ (π ^ m) = 0)
    (pair : ∀ x y, Q.ρ (f.pair x y) = f'.pair (Q.p x) (Q.p y))
    (char : ∀ g, Q.ρ (χ g) = χ' g) :
    (U.positive Q).Good f' χ' :=
  U.good Q kill pair char (s.generators integral U)

end Data
end Selmer.WeilLocal

#print axioms Selmer.WeilLocal.Layer.cup_continuous
#print axioms Selmer.WeilLocal.Data.primitive
#print axioms Selmer.WeilLocal.Data.generators
#print axioms Selmer.WeilLocal.Data.good
