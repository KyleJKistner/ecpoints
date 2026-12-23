import MRField.Release.Selmer.BarSymmetry
import MRField.Release.Selmer.JetCoeff
import MRField.Release.Selmer.Primitive

/-!
# Subcomplexes of the evaluated Selmer fibre

Restrict the ordinary inhomogeneous differentials to submodules of actual
cochains. The maps to the raw terms are inclusions. Neither compatibility
with the middle differential nor injectivity of evaluation is an input.

The trace need only descend on admissible compact boundaries. The positive
product is treated separately at each place, allowing both isotropic
submodules and positive conditions concentrated in degrees zero and one.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Selmer.Subcomplex

open Boundary Bar RawFibre BarSymmetry

variable {E V Γ S : Type*} [CommRing E] [AddCommGroup V] [Module E V] [Group Γ]
  (A : Sites Γ S) (L : Γ →* Module.End E V)

/-- The differential on the full, unrestricted degree-one term. -/
def linear : One A V →ₗ[E] Two A V where
  toFun := diff A L
  map_add' x y := by
    apply Prod.ext
    · funext g h
      simp only [diff, d1, Prod.fst_add, Pi.add_apply, map_add]
      abel
    · apply Prod.ext
      · funext v g h
        simp only [diff, d1, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
        abel
      · funext v g
        simp only [diff, d0, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
        abel
  map_smul' r x := by
    apply Prod.ext
    · funext g h
      simp only [diff, d1, Prod.smul_fst, Pi.smul_apply, map_smul, smul_sub,
        smul_add, RingHom.id_apply]
    · apply Prod.ext
      · funext v g h
        simp only [diff, d1, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          map_smul, smul_sub, smul_add, RingHom.id_apply]
      · funext v g
        simp only [diff, d0, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          map_smul, smul_sub, RingHom.id_apply]

variable (X : Submodule E (One A V)) (Y : Submodule E (Two A V))
  (stable : ∀ x : X, diff A L x.val ∈ Y)

/-- The restricted differential. -/
def restrict : X →ₗ[E] Y :=
  ((linear A L).comp X.subtype).codRestrict Y stable

@[simp] theorem restrict_val (x : X) :
    (restrict A L X Y stable x).val = diff A L x.val := rfl

section Data
variable [StarRing E] (f : Translation.Form E V) (χ : Γ →* E) (tr : A.Top E →ₗ[E] E)
  (sim : ∀ g u v, f.pair (L g u) (L g v) = χ g * f.pair u v)

abbrev Compact := ∀ x y : X, tr (cob A χ (cup11 f L x.val.1 y.val.1)
  (side A f L x.val y.val)) = 0

abbrev Isotropic := ∀ x y : X, tr (0, positive A f L x.val y.val) = 0

variable (compact : Compact A L X f χ tr) (iso : Isotropic A L X f tr)

/-- Canonical evaluation and traced products for a pair of submodules. -/
def data : RawFibre.Data A f L χ (restrict A L X Y stable) where
  a := X.subtype
  b := Y.subtype
  faithful := Subtype.val_injective
  comm _ := rfl
  tr := tr
  sim := sim
  compact := compact
  iso := iso

@[simp] theorem eval_one (x : X) :
    (data A L X Y stable f χ tr sim compact iso).a x = x.val := rfl

@[simp] theorem eval_two (y : Y) :
    (data A L X Y stable f χ tr sim compact iso).b y = y.val := rfl

include stable sim compact iso in
theorem traced (x y : X) :
    tr (left A f L (diff A L x.val) y.val) =
      tr (right A f L x.val (diff A L y.val)) :=
  (data A L X Y stable f χ tr sim compact iso).chain x y

end Data

abbrev Three (V : Type*) :=
  (Γ → Γ → Γ → V) × (∀ v, A.D v → A.D v → A.D v → V) × A.Local V

/-- The next fibre differential. The positive degree-three component is
retained, even though transposition uses only the other two components. -/
def upper (z : Two A V) : Three A V :=
  (d2 L z.1, fun v => d2 (L.comp (A.loc v)) (z.2.1 v),
    fun v => (fun g h => z.1 (A.loc v g) (A.loc v h)) - z.2.1 v -
      d1 (L.comp (A.loc v)) (z.2.2 v))

theorem closed {z : Two A V} (hz : upper A L z = 0) : Closed A L z := by
  refine ⟨congrArg Prod.fst hz, fun v => ?_⟩
  exact (sub_eq_zero.mp (congrArg (fun w : Three A V => w.2.2 v) hz)).symm

theorem upper_diff (x : One A V) : upper A L (diff A L x) = 0 := by
  refine Prod.ext (d2_d1 L x.1) (Prod.ext (funext fun v => d2_d1 _ (x.2.1 v)) ?_)
  funext v g h
  simp only [upper, diff, d0, d1, MonoidHom.comp_apply, Pi.sub_apply,
    Prod.snd_zero, Pi.zero_apply, map_mul, Module.End.mul_apply, map_sub]
  abel

theorem diff_bottom (u : V) (v : S → V) : diff A L (bottom A L u v) = 0 := by
  refine Prod.ext (d1_d0 L u) (Prod.ext (funext fun s => d1_d0 _ (v s)) ?_)
  funext s g
  simp only [diff, bottom, d0, MonoidHom.comp_apply, Prod.snd_zero, Pi.zero_apply, map_sub]
  abel

def linear₂ : Two A V →ₗ[E] Three A V where
  toFun := upper A L
  map_add' x y := by
    apply Prod.ext
    · funext g h k
      simp only [upper, d2, Prod.fst_add, Pi.add_apply, map_add]
      abel
    · apply Prod.ext
      · funext v g h k
        simp only [upper, d2, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
        abel
      · funext v g h
        simp only [upper, d1, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply, map_add]
        abel
  map_smul' r x := by
    apply Prod.ext
    · funext g h k
      simp only [upper, d2, Prod.smul_fst, Pi.smul_apply, map_smul, smul_sub,
        smul_add, RingHom.id_apply]
    · apply Prod.ext
      · funext v g h k
        simp only [upper, d2, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_sub,
          smul_add, RingHom.id_apply]
      · funext v g h
        simp only [upper, d1, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          Pi.sub_apply, map_smul, smul_sub, smul_add, RingHom.id_apply]

def linear₀ : V × (S → V) →ₗ[E] One A V where
  toFun x := bottom A L x.1 x.2
  map_add' x y := by
    apply Prod.ext
    · funext g
      simp only [bottom, d0, Prod.fst_add, Pi.add_apply, map_add]
      abel
    · apply Prod.ext
      · funext v g
        simp only [bottom, d0, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
        abel
      · funext v
        simp only [bottom, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        abel
  map_smul' r x := by
    apply Prod.ext
    · funext g
      simp only [bottom, d0, Prod.smul_fst, Pi.smul_apply, map_smul, smul_sub,
        RingHom.id_apply]
    · apply Prod.ext
      · funext v g
        simp only [bottom, d0, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_sub,
          RingHom.id_apply]
      · funext v
        simp only [bottom, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_sub,
          RingHom.id_apply]

variable (B : Submodule E (V × (S → V))) (Z : Submodule E (Three A V))
  (low : ∀ x : B, bottom A L x.val.1 x.val.2 ∈ X)
  (high : ∀ z : Y, upper A L z.val ∈ Z)

def restrict₀ : B →ₗ[E] X :=
  ((linear₀ A L).comp B.subtype).codRestrict X low

def restrict₂ : Y →ₗ[E] Z :=
  ((linear₂ A L).comp Y.subtype).codRestrict Z high

@[simp] theorem restrict₀_val (x : B) :
    (restrict₀ A L X B low x).val = bottom A L x.val.1 x.val.2 := rfl

@[simp] theorem restrict₂_val (z : Y) :
    (restrict₂ A L Y Z high z).val = upper A L z.val := rfl

theorem exact_kernel (z : Y) :
    restrict₂ A L Y Z high z = 0 ↔ upper A L z.val = 0 :=
  ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem square₀ : restrict A L X Y stable ∘ₗ restrict₀ A L X B low = 0 :=
  LinearMap.ext fun x => Subtype.ext (diff_bottom A L x.val.1 x.val.2)

theorem square₁ : restrict₂ A L Y Z high ∘ₗ restrict A L X Y stable = 0 :=
  LinearMap.ext fun x => Subtype.ext (upper_diff A L x.val)

section Admissible
open Filter Primitive
variable [StarRing E] (f : Translation.Form E V) (χ : Γ →* E) (tr : A.Top E →ₗ[E] E)
  (N : Γ → Filter Γ) (M : ∀ v, A.D v → Filter (A.D v))

/-- The only descent property needed of the extended trace. -/
def Descends : Prop := ∀ a b, LC₂ N a → (∀ v, LC₁ (M v) (b v)) →
  tr (cob A χ a b) = 0

/-- Exact local positive products have zero trace. The primitives can
be selected separately for every pair of inputs and every place. -/
theorem iso_of_exact (kill : Descends A χ tr N M)
    (exactness : ∀ (x y : X) v, ∃ b, LC₁ (M v) b ∧
      s1 (χ.comp (A.loc v)) b = positive A f L x.val y.val v) :
    Isotropic A L X f tr := by
  intro x y
  choose b hb he using exactness x y
  have h : cob A χ 0 b = -((0, positive A f L x.val y.val) : A.Top E) := by
    apply Prod.ext
    · funext g l k
      simp [cob, s2, Boundary.d₂]
    · funext v g l
      simp [cob, Sites.restrict₂, he v]
  have hz : LC₂ N (0 : Γ → Γ → E) := fun _ _ =>
    ⟨Set.univ, univ_mem, Set.univ, univ_mem, fun _ _ _ _ => rfl⟩
  have ht := kill 0 b hz hb
  rw [h, map_neg, neg_eq_zero] at ht
  exact ht

/-- Ordinary places use a stable isotropic submodule in all degrees.
A positive complex ending in degree one instead uses exactness of
its local scalar two-products. -/
def LocalCondition (v : S) : Prop :=
  (∃ U : Submodule E V,
    (∀ g w, w ∈ U → L (A.loc v g) w ∈ U) ∧
    (∀ u ∈ U, ∀ w ∈ U, f.pair u w = 0) ∧
    (∀ x : B, x.val.2 v ∈ U) ∧
    (∀ (x : X) g, x.val.2.1 v g ∈ U) ∧
    (∀ (z : Y) g h, z.val.2.1 v g h ∈ U)) ∨
  ((∀ z : Y, z.val.2.1 v = 0) ∧
    ∀ x y : X, ∃ b, LC₁ (M v) b ∧
      s1 (χ.comp (A.loc v)) b = positive A f L x.val y.val v)

/-- The continuity and local conditions on the actual submodules. The
rectangle condition is continuity of multiplication at (g,h). -/
structure Admissible : Prop where
  mul : ∀ g h, ∀ U ∈ N (g*h), ∃ P ∈ N g, ∃ Q ∈ N h,
    ∀ a ∈ P, ∀ b ∈ Q, a*b ∈ U
  loc : ∀ v g, Tendsto (A.loc v) (M v g) (N (A.loc v g))
  act : LC₁ N L
  one : ∀ x : X, LC₁ N x.val.1
  plus : ∀ (x : X) v, LC₁ (M v) (x.val.2.1 v)
  two : ∀ z : Y, LC₂ N z.val.1
  corr : ∀ (z : Y) v, LC₁ (M v) (z.val.2.2 v)
  sites : ∀ v, LocalCondition A L X Y B f χ M v

namespace Admissible
variable {A L X Y B f χ tr N M} (H : Admissible A L X Y B f χ N M)
  (kill : Descends A χ tr N M)
include H

theorem positive_exact (x y : X) (v : S) :
    ∃ b, LC₁ (M v) b ∧ s1 (χ.comp (A.loc v)) b = positive A f L x.val y.val v := by
  rcases H.sites v with ⟨U,hU,hi,_,hX,_⟩ | ⟨_,he⟩
  · refine ⟨0, fun _ => Eventually.of_forall fun _ => rfl, ?_⟩
    funext g h
    have hz := hi _ (hX x g) _ (hU g _ (hX y h))
    simp [s1, positive, cup11, hz]
  · exact he x y

theorem positive_two (x : X) (z : Y) (v : S) :
    z.val.2.1 v = 0 ∨ ∀ s t u, f.pair (x.val.2.1 v s) (z.val.2.1 v t u) = 0 := by
  rcases H.sites v with ⟨_,_,hi,_,hX,hY⟩ | ⟨hz,_⟩
  · exact Or.inr (fun s t u => hi _ (hX x s) _ (hY z t u))
  · exact Or.inl (hz z)

theorem positive_bottom (x : B) (z : Y) (v : S) :
    cup20 f (L.comp (A.loc v)) (z.val.2.1 v) (x.val.2 v) = 0 := by
  funext g h
  rcases H.sites v with ⟨_,hU,hi,hB,_,hY⟩ | ⟨hz,_⟩
  · exact hi _ (hY z g h) _ (hU (g*h) _ (hB x))
  · simp [cup20, hz z]

theorem lc_cup (x y : X) : LC₂ N (cup11 f L x.val.1 y.val.1) := by
  intro g h
  refine ⟨_, (H.one x g).and (H.act g), _, H.one y h, ?_⟩
  intro g' hg h' hh
  change x.val.1 g' = x.val.1 g ∧ L g' = L g at hg
  change y.val.1 h' = y.val.1 h at hh
  rw [cup11, hg.1, hg.2, hh, cup11]

theorem lc_side (x y : X) (v : S) : LC₁ (M v) (side A f L x.val y.val v) := by
  intro g
  have ha := (H.loc v g).eventually (H.act _)
  have hb := (H.loc v g).eventually (H.one y _)
  refine ((ha.and hb).and (H.plus x v g)).mono fun h e => ?_
  simp only [side, cup01, cup10, Pi.sub_apply, Function.comp_apply, MonoidHom.comp_apply,
    e.1.1, e.1.2, e.2]

theorem lc_homotopy (x : X) (z : Y) : LC₂ N (H12 f x.val.1 z.val.1) := by
  intro g h
  obtain ⟨P,hP,Q,hQ,hm⟩ := H.mul g h _ (H.one x (g*h))
  obtain ⟨U,hU,W,hW,ht⟩ := H.two z g h
  refine ⟨P ∩ U, inter_mem hP hU, Q ∩ W, inter_mem hQ hW, ?_⟩
  intro a ha b hb
  have hx : x.val.1 (a*b) = x.val.1 (g*h) := hm a ha.1 b hb.1
  rw [H12, hx, ht a ha.2 b hb.2, H12]

theorem lc_primitive (x : X) (z : Y) (v : S) :
    LC₁ (M v) (primitive A f L x.val z.val v) := by
  intro g
  have ha := (H.loc v g).eventually (H.one x _)
  refine (ha.and (H.corr z v g)).mono fun h e => ?_
  simp only [primitive, H11, cup01, Function.comp_apply, Pi.sub_apply, e.1, e.2]

theorem lc_upper (z : Y) (u : V) : LC₂ N (cup20 f L z.val.1 u) := by
  intro g h
  obtain ⟨P,hP,Q,hQ,hm⟩ := H.mul g h _ (H.act (g*h))
  obtain ⟨U,hU,W,hW,ht⟩ := H.two z g h
  refine ⟨P ∩ U, inter_mem hP hU, Q ∩ W, inter_mem hQ hW, ?_⟩
  intro a ha b hb
  have hx : L (a*b) = L (g*h) := hm a ha.1 b hb.1
  rw [cup20, hx, ht a ha.2 b hb.2, cup20]

theorem lc_lower (z : Y) (u : V) (v : S) :
    LC₁ (M v) (cup10 f (L.comp (A.loc v)) (z.val.2.2 v) u) := by
  intro g
  have ha := (H.loc v g).eventually (H.act _)
  refine (ha.and (H.corr z v g)).mono fun h e => ?_
  simp only [cup10, MonoidHom.comp_apply, e.1, e.2]

include kill

theorem compact : Compact A L X f χ tr :=
  fun x y => kill _ _ (H.lc_cup x y) (H.lc_side x y)

theorem iso : Isotropic A L X f tr :=
  iso_of_exact A L X f χ tr N M kill H.positive_exact

variable {stable low}
  (sim : ∀ g u v, f.pair (L g u) (L g v) = χ g * f.pair u v)

/-- Evaluation constructed solely from the continuity, local and trace
conditions and the ordinary similitude law. -/
def evaluated (stable : ∀ x : X, diff A L x.val ∈ Y) :
    RawFibre.Data A f L χ (restrict A L X Y stable) :=
  data A L X Y stable f χ tr sim (H.compact kill) (H.iso kill)

variable {C₃ : Type*} [AddCommGroup C₃] [Module E C₃] {g : Y →ₗ[E] C₃}

theorem inputs (criterion : ∀ z, g z = 0 ↔ upper A L z.val = 0) :
    Inputs (H.evaluated kill sim stable) g where
  closed z hz := Subcomplex.closed A L ((criterion z).mp hz)
  positive x z _ := H.positive_two x z
  compact x z _ := kill _ _ (H.lc_homotopy x z) (H.lc_primitive x z)

theorem bottomInputs :
    BottomInputs (H.evaluated kill sim stable) (restrict₀ A L X B low) g where
  eval x := ⟨x.val.1, x.val.2, rfl, fun z _ =>
    ⟨H.positive_bottom x z, kill _ _ (H.lc_upper z _) (H.lc_lower z _)⟩⟩

open Presentation Reduction Comparison Matrix
variable {ι U P : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup P] [Module E P] [AddCommGroup U] [Module E U]
  {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module E (C j)]
  {d₂ : Y →ₗ[E] C 0} {d : ∀ j, C j →ₗ[E] C (j+1)}
  [Finite E] {I : Ideal E} [I.IsMaximal] {n : ℕ} {t : E}
  {h : (ι → E) →ₗ[E] X} {k : (ι → E) →ₗ[E] Y}
  {u : U →ₗ[E] X} {v : P →ₗ[E] Y}

/-- The skew presentation for actual submodules. The first two
square-zero identities, both evaluation maps, and all product and
transpose identities follow from the cochains. For the canonical
third term the criterion is exactly 'Subcomplex.exact_kernel'. -/
theorem minimal_skew [Module.Projective E X] [Module.Projective E Y]
    [∀ j, Module.Projective E (C j)]
    (criterion : ∀ z, d₂ z = 0 ↔ upper A L z.val = 0)
    (hI : I ^ n = 0) (z₃ : d 0 ∘ₗ d₂ = 0) (zz : ∀ j, d (j+1) ∘ₗ d j = 0)
    (decomp : Tail.LowDegrees I (restrict₀ A L X B low) (restrict A L X Y stable) d₂ h u k v)
    (he : Tail.ExactMod I d₂ (d 0)) (hh : ∀ j, Tail.ExactMod I (d j) (d (j+1)))
    (fix : ∀ r, Ideal.Quotient.mk I (star r) = Ideal.Quotient.mk I r)
    (ht : t + t = 1)
    (radical : ∀ z : Y, upper A L z.val = 0 →
      (∀ x : X, restrict A L X Y stable x ∈ I • (⊤ : Submodule E Y) →
        tr (left A f L z.val x.val) ∈ I) →
      ∃ x, z - restrict A L X Y stable x ∈ I • (⊤ : Submodule E Y)) :
    ∃ m : Matrix ι ι E, ∃ T : Tail.Model (restrict₀ A L X B low)
      (restrict A L X Y stable) d₂ d (d₂ ∘ₗ v) (action m),
      IsPresentation I t h (H.evaluated kill sim stable).cups T := by
  have z₂ : d₂ ∘ₗ restrict A L X Y stable = 0 :=
    LinearMap.ext fun x => (criterion _).mpr (upper_diff A L x.val)
  exact BarSymmetry.minimal_skew hI (square₀ A L X Y stable B low) z₂ z₃ zz decomp he hh
    (H.inputs kill sim criterion) (H.bottomInputs kill sim) fix ht
    (fun z hz => radical z ((criterion z).mp hz))

end Admissible

end Admissible

section Infinitesimal
open Primitive DualNumber Frobenius Filter
open scoped Selmer.Pairing
variable {R W Δ ι : Type*} [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
  [Group Δ] {f : Translation.Form R W} (c : Cochain f Δ ι) (δ : Direction Δ R)
  (π : Γ →* Δ) (M : ∀ v, A.D v → Filter (A.D v))

/-- The induced positive submodule in the two-coordinate model. -/
def jetSubmodule (U : Submodule R W) : Submodule R[ε] (Jet.V R W) where
  carrier := {x | Jet.fst x ∈ U ∧ Jet.snd x ∈ U}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact ⟨by rw [map_add]; exact U.add_mem ha.1 hb.1,
      by rw [map_add]; exact U.add_mem ha.2 hb.2⟩
  smul_mem' := by
    intro r a ha
    exact ⟨U.smul_mem _ ha.1, U.add_mem (U.smul_mem _ ha.2) (U.smul_mem _ ha.1)⟩

theorem jet_stable (U : Submodule R W) (g : Δ)
    (stable : ∀ w ∈ U, c.L g w ∈ U) (x : Jet.V R W) (hx : x ∈ jetSubmodule U) :
    Jet.L c δ g x ∈ jetSubmodule U :=
  ⟨stable _ hx.1, U.sub_mem (stable _ hx.2) (U.smul_mem _ (stable _ hx.1))⟩

theorem jet_isotropic (U : Submodule R W) (iso : ∀ u ∈ U, ∀ w ∈ U, f.pair u w = 0)
    (x : Jet.V R W) (hx : x ∈ jetSubmodule U) (y : Jet.V R W) (hy : y ∈ jetSubmodule U) :
    (Jet.form f).pair x y = 0 := by
  apply TrivSqZeroExt.ext
  · exact iso _ hx.1 _ hy.1
  · rw [Jet.snd_pair, iso _ hx.2 _ hy.1, iso _ hx.1 _ hy.2, sub_zero]
    rfl

variable (X' : Submodule R[ε] (One A (Jet.V R W)))
  (Y' : Submodule R[ε] (Two A (Jet.V R W)))
  (B' : Submodule R[ε] (Jet.V R W × (S → Jet.V R W)))
  (v : S)

theorem ordinaryJet (U : Submodule R W)
    (stable : ∀ g w, w ∈ U → c.L (π (A.loc v g)) w ∈ U)
    (iso : ∀ u ∈ U, ∀ w ∈ U, f.pair u w = 0)
    (hB : ∀ x : B', x.val.2 v ∈ jetSubmodule U)
    (hX : ∀ (x : X') g, x.val.2.1 v g ∈ jetSubmodule U)
    (hY : ∀ (z : Y') g h, z.val.2.1 v g h ∈ jetSubmodule U) :
    LocalCondition A ((Jet.L c δ).comp π) X' Y' B' (Jet.form f) ((Jet.chi c).comp π) M v :=
  Or.inl ⟨jetSubmodule U, fun g => jet_stable c δ U _ (stable g),
    jet_isotropic U iso, hB, hX, hY⟩

def component (j : Bool) (w : Jet.V R W) := if j then Jet.snd w else Jet.fst w

/-- At a two-term positive condition with locally trivial twist,
take all base components as the family of local inputs. A primitive
for each pair gives the constant and antisymmetrized mixed primitives
over the dual numbers. No quadratic term is needed. -/
theorem shortJet (trivial : ∀ g, δ.ψ (π (A.loc v g)) = 0)
    (hz : ∀ z : Y', z.val.2.1 v = 0)
    (exactness : ∀ (x y : X') (i j : Bool), ∃ b, LC₁ (M v) b ∧
      s1 (c.χ.comp (π.comp (A.loc v))) b =
        cup11 f (c.L.comp (π.comp (A.loc v)))
          (fun g => component i (x.val.2.1 v g)) (fun g => component j (y.val.2.1 v g))) :
    LocalCondition A ((Jet.L c δ).comp π) X' Y' B' (Jet.form f) ((Jet.chi c).comp π) M v := by
  refine Or.inr ⟨hz, ?_⟩
  intro x y
  obtain ⟨a,ha,da⟩ := exactness x y false false
  obtain ⟨b,hb,db⟩ := exactness x y true false
  obtain ⟨e,he,de⟩ := exactness x y false true
  refine ⟨fun g => (a g, b g - e g), ?_, ?_⟩
  · intro g
    exact ((ha g).and ((hb g).and (he g))).mono fun h q => by simp only [q.1, q.2.1, q.2.2] <;> rfl
  · funext g h
    apply TrivSqZeroExt.ext
    · exact congrFun (congrFun da g) h
    · have h₁ := congrFun (congrFun db g) h
      have h₂ := congrFun (congrFun de g) h
      have proj (r s : R) : TrivSqZeroExt.snd ((r,s) : R[ε]) = s := rfl
      simp only [s1, cup11, component, Bool.false_eq_true, if_false, if_true,
        MonoidHom.comp_apply] at h₁ h₂
      simp only [s1, positive, cup11, MonoidHom.comp_apply, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_sub, DualNumber.snd_mul, Jet.snd_chi, Jet.fst_chi,
        zero_mul, zero_add, Jet.snd_pair, Jet.snd_L, Jet.fst_L, trivial,
        zero_smul, sub_zero, proj, mul_sub]
      rw [← h₁, ← h₂]
      abel

end Infinitesimal

end Selmer.Subcomplex

#print axioms Selmer.Subcomplex.data
#print axioms Selmer.Subcomplex.traced
#print axioms Selmer.Subcomplex.square₀
#print axioms Selmer.Subcomplex.square₁
#print axioms Selmer.Subcomplex.iso_of_exact
#print axioms Selmer.Subcomplex.Admissible.evaluated
#print axioms Selmer.Subcomplex.Admissible.inputs
#print axioms Selmer.Subcomplex.Admissible.bottomInputs
#print axioms Selmer.Subcomplex.Admissible.minimal_skew
#print axioms Selmer.Subcomplex.ordinaryJet
#print axioms Selmer.Subcomplex.shortJet
