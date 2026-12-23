import MRField.Release.Selmer.RawFibre
import MRField.Release.Selmer.Presentation

/-!
# Transposition directly on the evaluated fibre

For a degree-two cycle z and an arbitrary x of degree one, the
unprojected transpose defect splits as a compact boundary, the positive
cup-one term and an explicit linear error in the differential of x.
The error drops out modulo the ideal for a residual cycle. In particular
this argument does not need a lift of a residual cycle to an integral
cycle, or an assumption of residual cup-one homotopy.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.BarSymmetry

open Boundary Bar RawFibre

variable {R V Γ S : Type*} [CommRing R] [StarRing R] [AddCommGroup V]
  [Module R V] [Group Γ] (A : Sites Γ S) (f : Translation.Form R V)
  (L : Γ →* Module.End R V) (χ : Γ →* R)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

/-- The degree-two cycle conditions used in the transpose computation. -/
def Closed (z : Two A V) : Prop :=
  d2 L z.1 = 0 ∧ ∀ v, d1 (L.comp (A.loc v)) (z.2.2 v) =
    (fun g h => z.1 (A.loc v g) (A.loc v h)) - z.2.1 v

def primitive (x : One A V) (z : Two A V) (v : S) :=
  H11 f (x.1 ∘ A.loc v) (z.2.2 v) -
    cup01 f (L.comp (A.loc v)) (x.2.2 v) (z.2.2 v)

def support (x : One A V) (z : Two A V) : A.Local R :=
  fun v => H12 f (x.2.1 v) (z.2.1 v)

def correction (u z : Two A V) : A.Top R :=
  (H22 f L u.1 z.1, fun v =>
    cup11 f (L.comp (A.loc v)) (u.2.2 v) (z.2.2 v)
    - H12 f (u.2.2 v) (z.2.1 v)
    - H21 f (L.comp (A.loc v)) (fun g h => u.1 (A.loc v g) (A.loc v h)) (z.2.2 v))

include sim in
theorem local_transpose (a b : Γ → V) (z w : Γ → Γ → V) (x : V) (k : Γ → V)
    (hk : d1 L k = z - w) :
    let e := a - b - d0 L x
    cup02 f L x z - cup11 f L b k + star (cup11 f L k a + cup20 f L w x) =
      H12 f a z - s1 χ (H11 f a k - cup01 f L x k) - H12 f b w +
        (cup11 f L e k - H12 f e w - H21 f L (d1 L a) k) := by
  intro e
  have exchange : cup02 f L x z - cup11 f L b k =
      cup02 f L x w - cup11 f L a k + s1 χ (cup01 f L x k) + cup11 f L e k := by
    rw [leibniz01 f L χ sim, hk]
    funext g h
    simp only [e, cup02, cup11, Pi.sub_apply, Pi.add_apply, sub_left, sub_right]
    abel
  rw [exchange, star_add]
  calc
    _ = (cup02 f L x w + star (cup20 f L w x))
          - (cup11 f L a k - star (cup11 f L k a))
          + s1 χ (cup01 f L x k) + cup11 f L e k := by abel
    _ = _ := by
      rw [local_flip02 f L, local_flip11 f L χ sim, hk]
      funext g h
      simp only [e, H12, s1, Pi.sub_apply, Pi.add_apply, sub_left, sub_right, mul_sub]
      abel


def adj (A : Sites Γ S) (z : A.Top R) : A.Top R := (star z.1, star z.2)

include sim in
theorem transpose (x : One A V) (z : Two A V) (hz : Closed A L z) :
    right A f L x z + adj A (left A f L z x) =
      cob A χ (H12 f x.1 z.1) (primitive A f L x z) - (0, support A f x z) +
        correction A f L (diff A L x) z := by
  apply Prod.ext
  · change cup12 f L x.1 z.1 + star (cup21 f L z.1 x.1) =
      s2 χ (H12 f x.1 z.1) - 0 + H22 f L (d1 L x.1) z.1
    rw [global_flip f L χ sim, hz.1]
    have h0 : H13 f x.1 (0 : Γ → Γ → Γ → V) = 0 := by funext g h k; simp [H13]
    rw [h0, sub_zero, sub_zero]
  · funext v
    have ha :
        d1 (L.comp (A.loc v)) (x.1 ∘ A.loc v) =
          fun g h => d1 L x.1 (A.loc v g) (A.loc v h) := by
      funext g h
      simp only [d1, Function.comp_apply, MonoidHom.comp_apply, map_mul]
    have h := local_transpose f (L.comp (A.loc v)) (χ.comp (A.loc v))
      (fun g => sim (A.loc v g)) (x.1 ∘ A.loc v) (x.2.1 v)
      (fun g h => z.1 (A.loc v g) (A.loc v h)) (z.2.1 v)
      (x.2.2 v) (z.2.2 v) (hz.2 v)
    dsimp only at h
    rw [ha] at h
    have hr : H12 f (x.1 ∘ A.loc v) (fun g h => z.1 (A.loc v g) (A.loc v h)) =
        A.restrict₂ (H12 f x.1 z.1) v := H12_res f (A.loc v) x.1 z.1
    rw [hr] at h
    exact h

theorem correction_add (u v z : Two A V) :
    correction A f L (u+v) z = correction A f L u z + correction A f L v z := by
  apply Prod.ext
  · funext g h k
    simp only [correction, H22, Prod.fst_add, Pi.add_apply, f.add]
    abel
  · funext t g h
    simp only [correction, H12, H21, cup11, Prod.snd_add, Prod.fst_add, Pi.sub_apply,
      Pi.add_apply, f.add]
    abel

theorem correction_smul (r : R) (u z : Two A V) :
    correction A f L (r • u) z = r • correction A f L u z := by
  apply Prod.ext
  · funext g h k
    simp only [correction, H22, Prod.smul_fst, Pi.smul_apply, f.smul, smul_eq_mul, mul_sub]
  · funext t g h
    simp only [correction, H12, H21, cup11, Prod.smul_snd, Prod.smul_fst, Pi.sub_apply,
      Pi.smul_apply, f.smul, smul_eq_mul, mul_sub, mul_neg]

def linearCorrection (z : Two A V) : Two A V →ₗ[R] A.Top R where
  toFun u := correction A f L u z
  map_add' u v := correction_add A f L u v z
  map_smul' r u := correction_smul A f L r u z


include sim in
/-- On two honest cycles, if the positive homotopy vanishes, the
transposition is a compact coboundary on the nose. -/
theorem transpose_boundary (x : One A V) (z : Two A V) (hx : diff A L x = 0)
    (hz : Closed A L z) (hp : support A f x z = 0) :
    right A f L x z + adj A (left A f L z x) =
      cob A χ (H12 f x.1 z.1) (primitive A f L x z) := by
  have e : correction A f L 0 z = 0 := map_zero (linearCorrection A f L z)
  rw [transpose A f L χ sim x z hz, hx, hp, e, add_zero]
  exact sub_zero _

theorem support_vanishes (x : One A V) (z : Two A V)
    (hp : ∀ v, z.2.1 v = 0 ∨
      ∀ a b c, f.pair (x.2.1 v a) (z.2.1 v b c) = 0) :
    support A f x z = 0 := by
  funext v g h
  rcases hp v with hz|hi
  · simp [support, H12, hz]
  · simp [support, H12, hi]

section Trace
variable (I : Ideal R)
open scoped Classical

def fibreIndicator (v : A.Top R) (s : R) : A.Top R :=
  (fun g h k => if v.1 g h k = s then 1 else 0,
   fun t g h => if v.2 t g h = s then 1 else 0)

omit [StarRing R] in
/-- Express both a cochain and its adjoint via their finitely many
coefficient values. The ambient groups need not be finite. -/
theorem indicator_sum [Fintype R] (v : A.Top R) (l : R → R) :
    ∑ s, l s • fibreIndicator A v s =
      ((fun g h k => l (v.1 g h k)), fun t g h => l (v.2 t g h)) := by
  apply Prod.ext
  · funext g h k
    simp [Prod.fst_sum, Finset.sum_apply, fibreIndicator, mul_ite]
  · funext t g h
    simp [Prod.snd_sum, Finset.sum_apply, fibreIndicator, mul_ite]

/-- Triviality of the involution on the residue field gives trace
equivariance there, even when the lifted trace was not equivariant. -/
theorem trace_adjoint [Finite R] (tr : A.Top R →ₗ[R] R) (v : A.Top R)
    (fix : ∀ r, Ideal.Quotient.mk I (star r) = Ideal.Quotient.mk I r) :
    Ideal.Quotient.mk I (tr (adj A v)) = Ideal.Quotient.mk I (tr v) := by
  letI := Fintype.ofFinite R
  calc
    _ = Ideal.Quotient.mk I (tr (∑ s, star s • fibreIndicator A v s)) := by
          rw [indicator_sum]
          rfl
    _ = Ideal.Quotient.mk I (tr (∑ s, s • fibreIndicator A v s)) := by
          simp only [map_sum, map_smul, smul_eq_mul, map_mul, fix]
    _ = _ := by rw [indicator_sum A v (fun r => r)]

end Trace


section Comparison
open Comparison Reduction Matrix
variable {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  [Module R X] [Module R Y] [Module R Z] {D : X →ₗ[R] Y}
  {A f L χ} {F : RawFibre.Data A f L χ D}
  {g : Y →ₗ[R] Z}

/-- A degree-two cycle has a closed global cochain and a local correction.
In the ordinary condition the positive inputs are in the isotropic line.
At a two-term positive condition the degree-two input vanishes. The
trace is tested only on the explicit compact boundaries formed here. -/
structure Inputs (F : RawFibre.Data A f L χ D) (g : Y →ₗ[R] Z) : Prop where
  closed : ∀ y, g y = 0 → Closed A L (F.b y)
  positive : ∀ x y, g y = 0 → ∀ v, (F.b y).2.1 v = 0 ∨
    ∀ s t u, f.pair ((F.a x).2.1 v s) ((F.b y).2.1 v t u) = 0
  compact : ∀ x y, g y = 0 → F.tr (cob A χ (H12 f (F.a x).1 (F.b y).1)
    (primitive A f L (F.a x) (F.b y))) = 0

variable {I : Ideal R}

theorem trace_identity (H : Inputs F g) (x : X) (y : Y) (hy : g y = 0) :
    F.cups.Q x y + F.tr (adj A (left A f L (F.b y) (F.a x))) =
      (F.tr ∘ₗ linearCorrection A f L (F.b y) ∘ₗ F.b) (D x) := by
  change F.tr (right A f L (F.a x) (F.b y)) + _ =
    F.tr (correction A f L (F.b (D x)) (F.b y))
  rw [← map_add, transpose A f L χ F.sim _ _ (H.closed y hy),
    support_vanishes A f _ _ (H.positive x y hy), ← F.comm, map_add, map_sub,
    H.compact x y hy]
  simp
  exact map_zero F.tr

variable [Finite R]

theorem residual_skew (H : Inputs F g)
    (fix : ∀ r, Ideal.Quotient.mk I (star r) = Ideal.Quotient.mk I r)
    {x : X} {y : Y} (hx : D x ∈ I • (⊤ : Submodule R Y)) (hy : g y = 0) :
    Ideal.Quotient.mk I (F.cups.Q x y) = -Ideal.Quotient.mk I (F.cups.P y x) := by
  have h := Reduction.map_filtration (F.tr ∘ₗ linearCorrection A f L (F.b y) ∘ₗ F.b) hx
  change (F.tr ∘ₗ linearCorrection A f L (F.b y) ∘ₗ F.b) (D x) ∈ I * (⊤ : Ideal R) at h
  rw [Ideal.mul_top, ← trace_identity H x y hy, ← Ideal.Quotient.eq_zero_iff_mem,
    map_add, trace_adjoint A I F.tr _ fix] at h
  exact eq_neg_of_add_eq_zero_left h


variable {ι : Type*} [Fintype ι] {M : Matrix ι ι R} {t : R}

theorem projected (H : Inputs F g)
    (fix : ∀ r, Ideal.Quotient.mk I (star r) = Ideal.Quotient.mk I r)
    (ht : t + t = 1) (hm : M.map (Ideal.Quotient.mk I) = 0)
    (T : Frame D M) (hy : ∀ i, g (T.Y i) = 0) :
    (Pairing.projection t (T.A F.cups) (T.Q F.cups)).map (Ideal.Quotient.mk I) =
      (T.A F.cups).map (Ideal.Quotient.mk I) := by
  have hh : Ideal.Quotient.mk I t + Ideal.Quotient.mk I t = 1 := by
    rw [← map_add, ht, map_one]
  apply Matrix.ext
  intro j i
  simp only [Pairing.projection, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, Frame.A, Frame.Q, Matrix.of_apply,
    smul_eq_mul, map_mul, map_sub, fix]
  rw [residual_skew H fix (T.residual_cycle hm j) (hy i), sub_neg_eq_add,
    mul_add, ← add_mul, hh, one_mul]

end Comparison

/-- The degree-zero differential in the same fibre signs. -/
def bottom (u : V) (v : S → V) : One A V :=
  (d0 L u, fun s => d0 (L.comp (A.loc s)) (v s), fun s => u - v s)

include sim in
theorem leibniz20 (z : Γ → Γ → V) (u : V) (hz : d2 L z = 0) :
    cup21 f L z (d0 L u) = s2 χ (cup20 f L z u) := by
  funext g h k
  have h₀ : L g (z h k) - z (g*h) k + z g (h*k) - z g h = 0 :=
    congrFun (congrFun (congrFun hz g) h) k
  have h₁ := congrArg (fun a => f.pair a (L (g*h*k) u)) h₀
  simp only [f.add, sub_left, f.zero_left, map_mul, Module.End.mul_apply, sim] at h₁
  simp only [cup21, d0, s2, Boundary.d₂, cup20, map_mul, Module.End.mul_apply, map_sub,
    sub_right]
  have h₂ := sub_eq_zero.mp h₁
  rw [h₂]


include sim in
theorem left_bottom (z : Two A V) (u : V) (v : S → V)
    (hz : Closed A L z) (hp : ∀ s, cup20 f (L.comp (A.loc s)) (z.2.1 s) (v s) = 0) :
    left A f L z (bottom A L u v) =
      cob A χ (cup20 f L z.1 u) (fun s => cup10 f (L.comp (A.loc s)) (z.2.2 s) u) := by
  apply Prod.ext
  · exact leibniz20 f L χ sim _ _ hz.1
  · funext s
    have hm := leibniz10 f (L.comp (A.loc s)) (χ.comp (A.loc s))
      (fun g => sim (A.loc s g)) (z.2.2 s) u
    have hd : (d0 L u ∘ A.loc s) = d0 (L.comp (A.loc s)) u := rfl
    change cup11 f _ (z.2.2 s) (d0 L u ∘ A.loc s) +
      cup20 f (L.comp (A.loc s)) (z.2.1 s) (u-v s) =
      A.restrict₂ (cup20 f L z.1 u) s - s1 (χ.comp (A.loc s))
        (cup10 f (L.comp (A.loc s)) (z.2.2 s) u)
    rw [hm, hz.2 s, hd]
    funext g h
    have he : f.pair (z.2.1 s g h) (L (A.loc s (g*h)) (v s)) = 0 :=
      congrFun (congrFun (hp s) g) h
    simp only [cup20, Sites.restrict₂, Pi.sub_apply, Pi.add_apply, map_sub,
      MonoidHom.comp_apply, sub_right, sub_left]
    rw [he, map_mul (A.loc s)]
    abel

section Presentation
open Presentation Reduction Comparison Matrix
variable {ι P X₀ X Y : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup P] [Module R P] [AddCommGroup X₀] [Module R X₀]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {C : ℕ → Type*} [∀ j, AddCommGroup (C j)] [∀ j, Module R (C j)]
  {d₀ : X₀ →ₗ[R] X} {D : X →ₗ[R] Y} {d₂ : Y →ₗ[R] C 0}
  {d : ∀ j, C j →ₗ[R] C (j+1)} {A f L χ}
  {F : RawFibre.Data A f L χ D}

/-- Evaluation of degree-zero inputs and trace vanishing on the
ordinary degree-zero compact boundary. The last local condition holds
on a stable isotropic line or if the positive two-cochain is zero. -/
structure BottomInputs (F : RawFibre.Data A f L χ D) (d₀ : X₀ →ₗ[R] X)
    {Z : Type*} [AddCommGroup Z] [Module R Z] (g : Y →ₗ[R] Z) : Prop where
  eval : ∀ x, ∃ u v, F.a (d₀ x) = bottom A L u v ∧
    ∀ y, g y = 0 →
      (∀ s, cup20 f (L.comp (A.loc s)) ((F.b y).2.1 s) (v s) = 0) ∧
      F.tr (cob A χ (cup20 f L (F.b y).1 u)
        (fun s => cup10 f (L.comp (A.loc s)) ((F.b y).2.2 s) u)) = 0

omit [Fintype ι] [DecidableEq ι] [AddCommGroup P] [Module R P] in
theorem boundary (H : Inputs F d₂) (B : BottomInputs F d₀ d₂)
    (y : Y) (hy : d₂ y = 0) (x : X₀) :
    F.cups.P y (d₀ x) = 0 := by
  obtain ⟨u,v,hx,h⟩ := B.eval x
  change F.tr (left A f L (F.b y) (F.a (d₀ x))) = 0
  rw [hx, left_bottom A f L χ F.sim _ _ _ (H.closed _ hy) (h y hy).1]
  exact (h y hy).2


variable [Finite R] {I : Ideal R} [I.IsMaximal] {n : ℕ} {t : R}
  {U : Type*} [AddCommGroup U] [Module R U]
  {h : (ι → R) →ₗ[R] X} {k : (ι → R) →ₗ[R] Y}
  {u : U →ₗ[R] X} {v : P →ₗ[R] Y}

/-- Produce the skew presentation from the evaluated group-cochain
operations, exactness and nondegeneracy. No abstract residual pairing
object or conjugation identity on the chosen trace is assumed. -/
theorem minimal_skew [Module.Projective R X] [Module.Projective R Y]
    [∀ j, Module.Projective R (C j)]
    (hI : I ^ n = 0) (z₁ : D ∘ₗ d₀ = 0) (z₂ : d₂ ∘ₗ D = 0)
    (z₃ : d 0 ∘ₗ d₂ = 0) (zz : ∀ j, d (j+1) ∘ₗ d j = 0)
    (low : Tail.LowDegrees I d₀ D d₂ h u k v)
    (he : Tail.ExactMod I d₂ (d 0)) (hh : ∀ j, Tail.ExactMod I (d j) (d (j+1)))
    (H : Inputs F d₂) (B : BottomInputs F d₀ d₂)
    (fix : ∀ r, Ideal.Quotient.mk I (star r) = Ideal.Quotient.mk I r)
    (ht : t + t = 1)
    (radical : ∀ y, d₂ y = 0 →
      (∀ x, D x ∈ I • (⊤ : Submodule R Y) → F.cups.P y x ∈ I) →
      ∃ z, y - D z ∈ I • (⊤ : Submodule R Y)) :
    ∃ M : Matrix ι ι R, ∃ T : Tail.Model d₀ D d₂ d (d₂ ∘ₗ v) (action M),
      IsPresentation I t h F.cups T := by
  obtain ⟨M, hm, T, hi⟩ := Tail.minimal_matrix hI z₁ z₂ z₃ zz low he hh
  let G := Frame.ofContraction T.low
  have hs (s : R) (hs : s ∈ I) : star s ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, fix, Ideal.Quotient.eq_zero_iff_mem.mpr hs]
  have closed (y : Y) (hy : T.b y = 0) : d₂ y = 0 := by
    rw [← LinearMap.mem_ker, T.ker_eq]
    exact hy
  have hu : IsUnit ((Pairing.projection t (G.A F.cups) (G.Q F.cups)).map
      (Ideal.Quotient.mk I)) := by
    rw [projected H fix ht hm G (fun i => LinearMap.congr_fun T.incl_top (Pi.single i 1))]
    apply Frame.unit_of_nondegenerate T.low F.cups hs hm
    · intro y hy x
      rw [boundary H B y (closed y hy) x]
      exact I.zero_mem
    · exact fun y hy => radical y (closed y hy)
  have hnil : I ^ n = ⊥ := hI
  have N := G.normalized F.cups ht hnil hu hm
  refine ⟨G.matrix F.cups t, change T N.unit, hi, N.skew, N.minimal, ?_, ?_, ?_⟩
  · obtain ⟨hA,hQ⟩ := change_blocks T F.cups N.unit
    dsimp only
    erw [hA,hQ]
    exact ⟨N.dual, N.reverse⟩
  · intro S _ _
    exact ⟨specializedCoker T N.unit S⟩
  · refine ⟨M,T,rfl,rfl,?_,rfl,N,?_⟩
    · exact LinearMap.ext fun x => congrArg T.low.i₂ ((Normalize.change N.unit).symm_apply_apply x)
    · intro S _ _ φ hφ
      exact Normalize.normalize_map ht (G.chain F.cups) hnil hu hm φ hφ

end Presentation

end Selmer.BarSymmetry

#print axioms Selmer.BarSymmetry.transpose
#print axioms Selmer.BarSymmetry.transpose_boundary
#print axioms Selmer.BarSymmetry.trace_adjoint
#print axioms Selmer.BarSymmetry.trace_identity
#print axioms Selmer.BarSymmetry.residual_skew
#print axioms Selmer.BarSymmetry.projected
#print axioms Selmer.BarSymmetry.left_bottom
#print axioms Selmer.BarSymmetry.boundary
#print axioms Selmer.BarSymmetry.minimal_skew

