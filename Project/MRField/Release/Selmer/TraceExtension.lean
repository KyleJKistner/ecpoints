import MRField.Release.Selmer.RawFibre
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Order.Filter.Tendsto

/-!
# Extending a scalar trace for use on raw functions

Let X be an arbitrary set and V a subspace of admissible k-valued functions on X.
For instance X can be the disjoint union of global triples and local pairs, with
admissibility meaning continuity into discrete coefficients. Pull back any trace
on a projected local target to the unprojected admissible functions first.

Over a field k we can extend a linear form on V, then extend coefficients to a
finite-dimensional k-algebra. The result on *all* functions is linear over the
algebra and commutes with coefficient maps. Its values on admissible functions
are determined by the original form. Outside this subspace we make no assertion
about its values on coboundaries.
-/
set_option autoImplicit false
noncomputable section

namespace Selmer.TraceExtension

variable {k X E F : Type*} [Field k] [AddCommGroup E] [Module k E]
  [FiniteDimensional k E]

/-- k-valued function times a fixed coefficient. -/
def simple (a : X → k) (z : E) (x : X) : E := a x • z

variable (k) in
def component (i : Fin (Module.finrank k E)) (a : X → E) (x : X) :=
  (Module.finBasis k E).repr (a x) i

/-- Expansion uses finitely many terms even if X is infinite. -/
theorem expand (a : X → E) :
    ∑ i, simple (component k i a) ((Module.finBasis k E) i) = a := by
  funext x
  rw [Finset.sum_apply]
  exact (Module.finBasis k E).sum_repr (a x)

/-- Coefficientwise extension of the linear form to vector values. -/
def vec (t : (X → k) →ₗ[k] k) (E : Type*) [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] : (X → E) →ₗ[k] E where
  toFun a := ∑ i, t (component k i a) • (Module.finBasis k E) i
  map_add' a b := by
    have hc (i : Fin (Module.finrank k E)) :
        component k i (a+b) = component k i a + component k i b := by
      funext x
      simp [component]
    simp only [hc, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    have hc (i : Fin (Module.finrank k E)) :
        component k i (r • a) = r • component k i a := by
      funext x
      simp [component]
    simp only [hc, map_smul, smul_assoc, RingHom.id_apply, Finset.smul_sum]

theorem vec_simple (t : (X → k) →ₗ[k] k) (a : X → k) (z : E) :
    vec t E (simple a z) = t a • z := by
  have hc (i : Fin (Module.finrank k E)) :
      component k i (simple a z) = (Module.finBasis k E).repr z i • a := by
    funext x
    simp [component, simple, mul_comm]
  change ∑ i, t (component k i (simple a z)) • (Module.finBasis k E) i = _
  conv_rhs => rw [← (Module.finBasis k E).sum_repr z, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc, map_smul, smul_eq_mul, mul_comm, mul_smul]


variable [AddCommGroup F] [Module k F] [FiniteDimensional k F]

/-- Naturality on all functions, for any k-linear coefficient map. -/
theorem natural (t : (X → k) →ₗ[k] k) (j : E →ₗ[k] F) (a : X → E) :
    vec t F (fun x => j (a x)) = j (vec t E a) := by
  change vec t F (j.compLeft X a) = _
  rw [← expand (k := k) a, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hj (f : X → k) (z : E) :
      j.compLeft X (simple f z) = simple f (j z) := by
    funext x
    exact j.map_smul (f x) z
  rw [hj, vec_simple, vec_simple, map_smul]

section Algebra
variable (A : Type*) [CommRing A] [Algebra k A] [FiniteDimensional k A]

/-- k-linearity promotes to A-linearity by naturality for multiplication. -/
def coeff (t : (X → k) →ₗ[k] k) : (X → A) →ₗ[A] A where
  toFun := vec t A
  map_add' := map_add _
  map_smul' s a := natural t (LinearMap.mulLeft k s) a

theorem coeff_simple (t : (X → k) →ₗ[k] k) (a : X → k) (z : A) :
    coeff A t (simple a z) = t a • z := vec_simple t a z

/-- The algebra can change along a quotient map. No projectivity condition
over the old coefficient algebra occurs. -/
theorem coeff_change {B : Type*} [CommRing B] [Algebra k B] [FiniteDimensional k B]
    (t : (X → k) →ₗ[k] k) (j : A →ₐ[k] B) (a : X → A) :
    coeff B t (fun x => j (a x)) = j (coeff A t a) :=
  natural t j.toLinearMap a

variable {V : Submodule k (X → k)} (τ : V →ₗ[k] k)

/-- Fix an extension over k once and use that choice at every precision. -/
def prolong (τ : V →ₗ[k] k) := Classical.choose τ.exists_extend

theorem prolong_eq (a : V) : prolong τ a.val = τ a :=
  LinearMap.congr_fun (Classical.choose_spec τ.exists_extend) a

theorem extends_simple (a : V) (z : A) :
    coeff A (prolong τ) (simple a.val z) = τ a • z := by
  rw [coeff_simple, prolong_eq]


/-- The admissible functions over the coefficient algebra. -/
def admitted (V : Submodule k (X → k)) : Submodule A (X → A) :=
  Submodule.span A {a | ∃ f : V, ∃ z : A, a = simple f.val z}

omit [FiniteDimensional k A] in
theorem simple_mem (f : V) (z : A) : simple f.val z ∈ admitted A V :=
  Submodule.subset_span ⟨f,z,rfl⟩

omit [FiniteDimensional k A] in
/-- The value on the admissible space is uniquely determined by simple functions. -/
theorem agree_on_admitted {U Z : (X → A) →ₗ[A] A}
    (eq : ∀ (f : V) (z : A), U (simple f.val z) = Z (simple f.val z))
    {a : X → A} (ha : a ∈ admitted A V) : U a = Z a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f,z,rfl⟩ := hx
    exact eq f z
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul _ _ _ hx => rw [map_smul, map_smul, hx]

theorem agrees {U : (X → A) →ₗ[A] A}
    (eq : ∀ (f : V) (z : A), U (simple f.val z) = τ f • z)
    {a : X → A} (ha : a ∈ admitted A V) : U a = coeff A (prolong τ) a :=
  agree_on_admitted A (fun f z => (eq f z).trans (extends_simple A τ f z).symm) ha

/-- A function with admissible coordinates belongs to the scalar extension. -/
theorem mem_of_components (a : X → A)
    (h : ∀ i, component k i a ∈ V) : a ∈ admitted A V := by
  rw [← expand (k := k) a]
  apply Submodule.sum_mem
  exact fun i _ => simple_mem A ⟨_,h i⟩ _

omit [FiniteDimensional k A] in
/-- Conversely all k-linear readings of an admissible function are admissible. -/
theorem all_readings {a : X → A} (ha : a ∈ admitted A V) (u : A →ₗ[k] k) :
    (fun x => u (a x)) ∈ V := by
  induction ha using Submodule.span_induction generalizing u with
  | mem _ hx =>
    obtain ⟨f,z,rfl⟩ := hx
    have hz : (fun x => u (simple f.val z x)) = u z • f.val := by
      funext x
      simp [simple, mul_comm]
    rw [hz]
    exact V.smul_mem _ f.property
  | zero =>
    simpa only [Pi.zero_apply, map_zero] using! V.zero_mem
  | add x y _ _ hx hy =>
    simpa only [Pi.add_apply, map_add] using! V.add_mem (hx u) (hy u)
  | smul a x _ hx => exact hx (u.comp (LinearMap.mulLeft k a))

/-- Coordinate test for the admissible submodule. -/
theorem mem_iff (a : X → A) :
    a ∈ admitted A V ↔ ∀ i, component k i a ∈ V :=
  ⟨fun ha i => all_readings A ha ((Module.finBasis k A).coord i),
    mem_of_components A a⟩


section Split
variable (V : Submodule k (X → k))

/-- Arbitrary k-linear retraction onto admissible scalar functions. -/
def retract : (X → k) →ₗ[k] V :=
  Classical.choose (V.subtype.exists_leftInverse_of_injective V.ker_subtype)

theorem retract_eq (f : V) : retract V f.val = f :=
  LinearMap.congr_fun (Classical.choose_spec
    (V.subtype.exists_leftInverse_of_injective V.ker_subtype)) f

/-- The retraction over A is defined by extending the functionals
obtained by evaluating the scalar retraction one point at a time. -/
def project : (X → A) →ₗ[A] (X → A) :=
  LinearMap.pi (fun x => coeff A ((LinearMap.proj x).comp (V.subtype.comp (retract V))))

theorem project_eq (a : X → A) :
    project A V a =
      ∑ i, simple (retract V (component k i a)).val ((Module.finBasis k A) i) := by
  funext x
  rw [Finset.sum_apply]
  rfl

theorem project_mem (a : X → A) : project A V a ∈ admitted A V := by
  rw [project_eq]
  apply Submodule.sum_mem
  exact fun i _ => simple_mem A (retract V (component k i a)) _

theorem project_fixes (a : X → A) (ha : a ∈ admitted A V) : project A V a = a := by
  rw [project_eq]
  apply Eq.trans _ (expand (k := k) a)
  apply Finset.sum_congr rfl
  intro i _
  let u : V := ⟨_, (mem_iff A a).mp ha i⟩
  exact congrArg (fun v : V => simple v.val ((Module.finBasis k A) i)) (retract_eq V u)

theorem project_simple (a : X → k) (z : A) :
    project A V (simple a z) = simple (retract V a).val z := by
  funext x
  exact coeff_simple A ((LinearMap.proj x).comp (V.subtype.comp (retract V))) a z

variable {V}

/-- Even a trace picked directly over A extends, with its *entire* restriction
fixed. This does not require A to be self-injective. -/
def extend (t : admitted A V →ₗ[A] A) : (X → A) →ₗ[A] A :=
  t.comp ((project A V).codRestrict (admitted A V) (project_mem A V))

theorem extend_eq (t : admitted A V →ₗ[A] A) (a : X → A) (ha : a ∈ admitted A V) :
    extend A t a = t ⟨a,ha⟩ := by
  apply congrArg t
  exact Subtype.ext (project_fixes A V a ha)

end Split
end Algebra


section Continuity
open Filter

/-- For a neighbourhood system N and discrete target, admissibility means
locally constant at each point. The filters may encode product topologies. -/
def LC (N : X → Filter X) (Y : Type*) (a : X → Y) : Prop :=
  ∀ x, ∀ᶠ y in N x, a y = a x

def localSpace (N : X → Filter X) (k : Type*) [Field k] : Submodule k (X → k) where
  carrier := {f | LC N k f}
  zero_mem' _ := Eventually.of_forall fun _ => rfl
  add_mem' := fun {_ _} hf hg x => ((hf x).and (hg x)).mono fun _ h =>
    congrArg₂ (·+·) h.1 h.2
  smul_mem' r _ h x := (h x).mono fun _ e => congrArg (r • ·) e

variable (k) (A : Type*) [CommRing A] [Algebra k A] [FiniteDimensional k A]

/-- Discrete-coefficient continuous cochains are precisely finite linear
combinations of admissible k-functions with arbitrary coefficients in A. -/
theorem continuous_iff (N : X → Filter X) (a : X → A) :
    a ∈ admitted A (localSpace N k) ↔ LC N A a := by
  constructor
  · intro ha
    induction ha using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨f,z,rfl⟩ := hx
      exact fun x => (f.property x).mono fun _ h => congrArg (· • z) h
    | zero => exact fun _ => Eventually.of_forall fun _ => rfl
    | add _ _ _ _ hf hg =>
      exact fun x => ((hf x).and (hg x)).mono fun _ h => congrArg₂ (·+·) h.1 h.2
    | smul r _ _ hf =>
      exact fun x => (hf x).mono fun _ h => congrArg (r • ·) h
  · intro ha
    apply mem_of_components A
    exact fun i x => (ha x).mono fun _ h =>
      congrArg (fun z => (Module.finBasis k A).repr z i) h

/-- An A-linear functional on the continuous submodule admits an A-linear
extension preserving every prescribed value, including values on noncycles. -/
theorem extend_continuous (N : X → Filter X)
    (τ : admitted A (localSpace N k) →ₗ[A] A) :
    ∃ T : (X → A) →ₗ[A] A,
      ∀ (a : X → A) (ha : LC N A a), T a = τ ⟨a, (continuous_iff k A N a).mpr ha⟩ :=
  ⟨extend A τ, fun a ha => extend_eq A τ a ((continuous_iff k A N a).mpr ha)⟩

/-- Uniqueness of the restriction, with no equality off that restriction. -/
theorem unique_on_continuous (N : X → Filter X) (U Z : (X → A) →ₗ[A] A)
    (eq : ∀ (f : X → k), LC N k f → ∀ z : A, U (simple f z) = Z (simple f z))
    (a : X → A) (ha : LC N A a) : U a = Z a :=
  agree_on_admitted A (fun f z => eq _ f.property z) ((continuous_iff k A N a).mpr ha)

end Continuity


section FirstOrder
open DualNumber TrivSqZeroExt

variable {R : Type*} [CommRing R]

/-- Strict base change of a raw trace to dual numbers, with no homotopy
or cohomology assumption. The old trace is recovered on all inputs. -/
def dual (t : (X → R) →ₗ[R] R) : (X → R[ε]) →ₗ[R[ε]] R[ε] where
  toFun a := (t (fun x => (a x).fst), t (fun x => (a x).snd))
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add t (fun x => (a x).fst) (fun x => (b x).fst)
    · exact map_add t (fun x => (a x).snd) (fun x => (b x).snd)
  map_smul' z a := by
    apply TrivSqZeroExt.ext
    · exact map_smul t z.fst (fun x => (a x).fst)
    · have h : (fun x => (z • a x).snd) =
          z.fst • (fun x => (a x).snd) + z.snd • (fun x => (a x).fst) := by
        funext x
        exact DualNumber.snd_mul z (a x)
      change t (fun x => (z • a x).snd) = (_ * _ : R[ε]).snd
      erw [h, map_add, map_smul, map_smul, DualNumber.snd_mul]
      rfl

@[simp] theorem dual_fst (t : (X → R) →ₗ[R] R) (a : X → R[ε]) :
    (dual t a).fst = t (fun x => (a x).fst) := rfl

@[simp] theorem dual_snd (t : (X → R) →ₗ[R] R) (a : X → R[ε]) :
    (dual t a).snd = t (fun x => (a x).snd) := rfl

variable [Algebra k R] [FiniteDimensional k R]

theorem dual_extends_trace (N : X → Filter X) (t : admitted R (localSpace N k) →ₗ[R] R)
    (a : X → R[ε]) (ha : LC N R[ε] a) :
    ∃ (x y : admitted R (localSpace N k)),
      x.val = (fun s => (a s).fst) ∧ y.val = (fun s => (a s).snd) ∧
      (dual (extend R t) a).fst = t x ∧ (dual (extend R t) a).snd = t y := by
  have hf := (continuous_iff k R N (fun s => (a s).fst)).mpr
    (fun s => (ha s).mono fun _ e => congrArg fst e)
  have hs := (continuous_iff k R N (fun s => (a s).snd)).mpr
    (fun s => (ha s).mono fun _ e => congrArg snd e)
  exact ⟨⟨_,hf⟩,⟨_,hs⟩,rfl,rfl,extend_eq R t _ hf,extend_eq R t _ hs⟩

end FirstOrder

end Selmer.TraceExtension


namespace Selmer.TraceExtension
open Boundary DualNumber TrivSqZeroExt

section Top
variable {Γ S R k : Type*} [Group Γ] (A : Sites Γ S) [CommRing R]

/-- One index type for the global and all local components of a raw
degree-three compact cochain. -/
abbrev Index := (Γ × Γ × Γ) ⊕ (Σ v, A.D v × A.D v)

def pack (R : Type*) [CommRing R] : A.Top R ≃ₗ[R] (Index A → R) where
  toFun t i := match i with
    | .inl (g,h,l) => t.1 g h l
    | .inr ⟨v,g,h⟩ => t.2 v g h
  invFun t := (fun g h l => t (.inl (g,h,l)),
    fun v g h => t (.inr ⟨v,g,h⟩))
  left_inv _ := rfl
  right_inv _ := by
    funext i
    rcases i with ⟨g,h,l⟩ | ⟨v,g,h⟩ <;> rfl
  map_add' _ _ := by
    funext i
    rcases i with ⟨g,h,l⟩ | ⟨v,g,h⟩ <;> rfl
  map_smul' _ _ := by
    funext i
    rcases i with ⟨g,h,l⟩ | ⟨v,g,h⟩ <;> rfl

def change {T B : Type*} (f : T → B) (z : A.Top T) : A.Top B :=
  (fun g h l => f (z.1 g h l), fun v g h => f (z.2 v g h))

theorem change_pack {B : Type*} [CommRing B] (f : R → B) (z : A.Top R) :
    pack A B (change A f z) = fun x => f (pack A R z x) := by
  funext i
  rcases i with ⟨g,h,l⟩ | ⟨v,g,h⟩ <;> rfl

/-- The raw deformed scalar trace constructed directly from the old one. -/
def dualTop (t : A.Top R →ₗ[R] R) : A.Top R[ε] →ₗ[R[ε]] R[ε] :=
  (dual (t.comp (pack A R).symm.toLinearMap)).comp (pack A R[ε]).toLinearMap

theorem dualTop_fst (t : A.Top R →ₗ[R] R) (a : A.Top R[ε]) :
    (dualTop A t a).fst = t (change A fst a) := rfl

theorem dualTop_snd (t : A.Top R →ₗ[R] R) (a : A.Top R[ε]) :
    (dualTop A t a).snd = t (change A snd a) := rfl

/-- Constant lifts recover the specified trace exactly on all cochains. -/
theorem dualTop_constant (t : A.Top R →ₗ[R] R) (a : A.Top R) :
    dualTop A t (change A inl a) = inl (t a) := by
  apply TrivSqZeroExt.ext
  · rfl
  · exact (map_zero t)

variable [Field k] [Algebra k R] [FiniteDimensional k R]

/-- A trace on admissible coefficients extends to the actual scalar
module used in the fibre formulas, preserving all admissible values. -/
theorem raw_trace (N : Index A → Filter (Index A))
    (τ : admitted R (localSpace N k) →ₗ[R] R) :
    ∃ t : A.Top R →ₗ[R] R,
      ∀ (a : A.Top R) (ha : LC N R (pack A R a)),
        t a = τ ⟨_, (continuous_iff k R N _).mpr ha⟩ :=
  ⟨(extend R τ).comp (pack A R).toLinearMap,
    fun _ ha => extend_eq R τ _ ((continuous_iff k R N _).mpr ha)⟩

end Top
end Selmer.TraceExtension


namespace Selmer.TraceExtension
open Boundary DualNumber TrivSqZeroExt RawFibre
open scoped Selmer.Pairing

variable {Γ S R : Type*} [Group Γ] [CommRing R] (A : Sites Γ S)

def chi (χ : Γ →* R) : Γ →* R[ε] :=
  (TrivSqZeroExt.inlHom R R).toMonoidHom.comp χ

theorem cob_fst (χ : Γ →* R) (b : Γ → Γ → R[ε]) (z : ∀ v, A.D v → R[ε]) :
    change A fst (cob A (chi χ) b z) =
      cob A χ (fun x y => (b x y).fst) (fun v x => (z v x).fst) := rfl

theorem cob_snd (χ : Γ →* R) (b : Γ → Γ → R[ε]) (z : ∀ v, A.D v → R[ε]) :
    change A snd (cob A (chi χ) b z) =
      cob A χ (fun x y => (b x y).snd) (fun v x => (z v x).snd) := by
  have aux (g : Γ) (a : R[ε]) : snd (chi χ g * a) = χ g * snd a := by
    change snd (inl (χ g) * a) = _
    rw [DualNumber.snd_mul, snd_inl, zero_mul, add_zero, fst_inl]
  apply Prod.ext
  · funext x y z
    simp only [change, cob, Bar.s2, d₂, snd_sub, snd_add, aux]
  · funext v x y
    simp only [change, cob, Bar.s1, Sites.restrict₂, MonoidHom.comp_apply,
      Pi.sub_apply, snd_sub, snd_add, aux]

/-- To annihilate a deformed boundary, only its two underlying scalar
boundaries are needed. There is no hypothesis on arbitrary functions. -/
theorem dualTop_boundary (t : A.Top R →ₗ[R] R) (χ : Γ →* R)
    (b : Γ → Γ → R[ε]) (z : ∀ v, A.D v → R[ε])
    (hb : t (cob A χ (fun x y => (b x y).fst) (fun v x => (z v x).fst)) = 0)
    (hz : t (cob A χ (fun x y => (b x y).snd) (fun v x => (z v x).snd)) = 0) :
    dualTop A t (cob A (chi χ) b z) = 0 := by
  apply TrivSqZeroExt.ext
  · rw [dualTop_fst, cob_fst, hb, fst_zero]
  · rw [dualTop_snd, cob_snd, hz, snd_zero]

/-- On a positive local product it is enough to have a primitive in each
of the two underlying scalar cochain groups. -/
theorem dualTop_local (t : A.Top R →ₗ[R] R) (χ : Γ →* R) (z : A.Local R[ε])
    (h : ∀ p : R[ε] → R, p = fst ∨ p = snd →
      ∃ a : ∀ v, A.D v → R, (∀ v, Bar.s1 (χ.comp (A.loc v)) (a v) =
        fun x y => p (z v x y)) ∧ t (cob A χ 0 a) = 0) :
    dualTop A t (0,z) = 0 := by
  have aux (p : R[ε] → R) (hp : p = fst ∨ p = snd) : t (change A p (0,z)) = 0 := by
    obtain ⟨a,ha,ht⟩ := h p hp
    have he : cob A χ 0 a = -change A p (0,z) := by
      apply Prod.ext
      · funext i j k
        rcases hp with rfl | rfl <;> simp [change, cob, Bar.s2, d₂]
      · funext v i j
        simp [cob, change, Sites.restrict₂, ha v]
    rw [he, map_neg, neg_eq_zero] at ht
    exact ht
  exact TrivSqZeroExt.ext (aux fst (Or.inl rfl)) (aux snd (Or.inr rfl))

end Selmer.TraceExtension


namespace Selmer.TraceExtension
open Boundary DualNumber TrivSqZeroExt

variable {Γ S R k : Type*} [Group Γ] (A : Sites Γ S)
  [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R]

/-- In the mixed-coefficient step the dual algebra is itself finite over k. -/
theorem dual_finite (k R : Type*) [Field k] [CommRing R] [Algebra k R]
    [FiniteDimensional k R] : FiniteDimensional k R[ε] := by
  let j : R[ε] →ₗ[k] R × R :=
    { toFun := fun z => (z.fst, z.snd)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective j (fun _ _ h =>
    TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

attribute [local instance] dual_finite

/-- One may start at the deformed level instead. This version keeps every
admissible value of the supplied deformed trace, without decomposing it as
a scalar extension from the old complex. -/
theorem extend_deformed (N : Index A → Filter (Index A))
    (τ : admitted R[ε] (localSpace N k) →ₗ[R[ε]] R[ε]) :
    ∃ T : A.Top R[ε] →ₗ[R[ε]] R[ε],
      ∀ (a : A.Top R[ε]) (ha : LC N R[ε] (pack A R[ε] a)),
        T a = τ ⟨_, (continuous_iff k R[ε] N _).mpr ha⟩ :=
  raw_trace A N τ

/-- Coefficient extension of a scalar trace commutes with reduction to the
old complex on arbitrary raw inputs. -/
theorem coeff_dual (t : (Index A → k) →ₗ[k] k) (a : A.Top R[ε]) :
    coeff R[ε] t (pack A R[ε] a) =
      dualTop A ((coeff R t).comp (pack A R).toLinearMap) a := by
  apply TrivSqZeroExt.ext
  · rw [dualTop_fst, LinearMap.comp_apply, LinearEquiv.coe_coe, change_pack]
    exact (coeff_change _ t (fstHom k R R) _).symm
  · rw [dualTop_snd, LinearMap.comp_apply, LinearEquiv.coe_coe, change_pack]
    exact (natural t ((sndHom R R).restrictScalars k) _).symm

end Selmer.TraceExtension

#print axioms Selmer.TraceExtension.natural
#print axioms Selmer.TraceExtension.coeff_change
#print axioms Selmer.TraceExtension.extends_simple
#print axioms Selmer.TraceExtension.agrees
#print axioms Selmer.TraceExtension.continuous_iff
#print axioms Selmer.TraceExtension.extend_continuous
#print axioms Selmer.TraceExtension.unique_on_continuous
#print axioms Selmer.TraceExtension.dual_extends_trace
#print axioms Selmer.TraceExtension.raw_trace
#print axioms Selmer.TraceExtension.dualTop_constant
#print axioms Selmer.TraceExtension.dualTop_boundary
#print axioms Selmer.TraceExtension.dualTop_local
#print axioms Selmer.TraceExtension.extend_deformed
#print axioms Selmer.TraceExtension.coeff_dual

