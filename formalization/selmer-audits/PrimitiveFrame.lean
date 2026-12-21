import PrimitiveTower
import NormalizedSwitch
import Selmer.FrameNormSigned

/-!
# Frame comparison on the primitive component

This follows the abstract point tower, transport and Weil comparison
in GeoBaseline, GeoFrame, FrameWeil, FrameConvert and FramePointTwist.
It changes the coefficient order, degree and point group simultaneously.
-/

set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch
open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
  Selmer.KummerPreimage Selmer.KummerPreimage.Tower Primitive Additive Normalize
open Matrix hiding mul_smul

section PowerPoints

variable {J k A : Type} [CommRing J] [StarRing J] [Field k] [Finite k] [IsDomain J]
  {Γ : Type*} [Group Γ] {N p a : ℕ} (C : Cyclo.Data J k N)
  [AddCommGroup A] [Module C.order A]

structure Points (p a : ℕ) (M : Γ →* AddMonoid.End A) (F : Γ → Filter Γ) where
  prime : Irreducible p
  order : N = p^(a+1)
  primitive : IsPrimitiveRoot C.u N
  size : Nat.card k = p
  complete : Complete C.π
  commute : ∀ g x, M g (C.rootInOrder • x) = C.rootInOrder • M g x
  orbit : ∀ x, LC₁ F (fun g => M g x)
  divisible : ∀ x : A, ∃ y, p • y = x
  first : (Two → k) ≃+ ((powerOrder C prime order primitive size).isogeny A).ker

namespace Points
variable {C} {M : Γ →* AddMonoid.End A} {F : Γ → Filter Γ} (D : Points C p a M F)

abbrev O := powerOrder C D.prime D.order D.primitive D.size

abbrev T := D.O.Tate A

def action := D.O.action M (fun g => C.commute_order _ (D.commute g))

theorem surj : Function.Surjective (D.O.isogeny A) := by
  have e : C.uniformInOrder * weight p (p^a) C.rootInOrder = (p : C.order) := by
    rw [Cyclo.Data.uniformInOrder,weight_left,relation C D.prime D.order D.primitive,sub_zero]
  intro x
  obtain ⟨y,rfl⟩ := D.divisible x
  exact ⟨weight p (p^a) C.rootInOrder • y, show
    C.uniformInOrder • weight p (p^a) C.rootInOrder • y = p • y by
      rw [← mul_smul,e,Nat.cast_smul_eq_nsmul]⟩

def tower : Tower C.π D.action F M :=
  D.O.tower M (fun g => C.commute_order _ (D.commute g)) D.surj D.orbit

theorem compatible : D.tower.Compatible :=
  D.O.compatible M (fun g => C.commute_order _ (D.commute g)) D.surj D.orbit

variable (e : (Two → J) ≃ₗ[J] D.T)

def frameMatrix : Γ →* Matrix Two Two J := KummerPreimage.matrices D.action e

variable (b : Γ →* Matrix Two Two J)
  (act : ∀ g x, e (b g *ᵥ x) = D.action g (e x))

def frameAt : Tower C.π (integral b) F M :=
  D.tower.reframe e _ (fun g x => by
    change e ((1 : J) • (b g *ᵥ x)) = _
    rw [one_smul,act])

theorem frameAt_compatible : (D.frameAt e b act).Compatible :=
  D.tower.reframe_compatible e _ _ D.compatible

end Points
end PowerPoints

section Weil
variable {R T Γ : Type*} [CommRing R] [AddCommGroup T] [Module R T] [Group Γ]
  (b : (Two → R) ≃ₗ[R] T) (L : Γ →* Module.End R T)
  (P : T →ₗ[R] T →ₗ[R] R) (alt : ∀ x, P x x = 0)

variable {J : Type} [CommRing J] (f : R →+* J)

variable [StarRing J] {k A : Type} [Field k] [Finite k]
  [IsDomain J] {p a nS : ℕ} {C : Cyclo.Data J k nS}
  [AddCommGroup A] [Module C.order A]
  {N : Γ → Filter Γ} {M : Γ →* AddMonoid.End A}
  (D : Points C p a M N) (F₀ : T →ₛₗ[f] D.T)

/-- The integral comparison is an isomorphism after scalar extension,
even though the input only checks the two first-kernel basis vectors. -/
theorem adapted_frame (first : ∀ i, D.tower.t 1 (F₀ (b (Pi.single i 1))) =
      (D.first (Pi.single i 1)).val) :
    ∃ e : (Two → J) ≃ₗ[J] D.T,
      (∀ x, e (f ∘ x) = F₀ (b x)) ∧
      (∀ x, D.tower.t 1 (e x) = (D.first (C.ρ ∘ x)).val) := by
  let E := extendBasis b f F₀
  have hf (x : Two → J) : D.tower.t 1 (E x) = (D.first (C.ρ ∘ x)).val := by
    unfold E extendBasis
    rw [Fintype.linearCombination_apply,map_sum,
      show C.ρ ∘ x = ∑ i, Pi.single i (C.ρ (x i)) from (Finset.univ_sum_single (C.ρ ∘ x)).symm,
      map_sum]
    change _ = D.tower.φ.ker.subtype (∑ i, D.first (Pi.single i (C.ρ (x i))))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => D.tower.column D.O.digits C.ρ C.kernel
      D.first i _ (first i) _
  have sep (x : D.T) (h : ∀ n : ℕ, ∃ v, x = C.π ^ n • v) : x = 0 :=
    D.tower.separate x (fun n => (D.tower.kernel n _).mpr (h n))
  have onto : Function.Surjective E := by
    apply generate D.complete sep E
    intro y
    let a : D.tower.φ.ker := ⟨D.tower.t 1 y,by simpa using D.tower.killed 1 y⟩
    choose x hx using fun i => C.surj (D.first.symm a i)
    refine ⟨x,?_⟩
    have h : D.tower.t 1 (y - E x) = 0 := by
      rw [map_sub,hf,show C.ρ ∘ x = D.first.symm a from funext hx,D.first.apply_symm_apply]
      exact sub_self _
    simpa using (D.tower.kernel _ _).mp h
  have inj : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have div (n : ℕ) (w : Two → J) (hw : E w = 0) : ∃ v, w = C.π ^ n • v := by
      induction n generalizing w with
      | zero => exact ⟨w,by rw [pow_zero,one_smul]⟩
      | succ n ih =>
        have h : C.ρ ∘ w = 0 := by
          apply D.first.injective
          rw [map_zero]
          exact Subtype.ext ((hf w).symm.trans (by rw [hw,map_zero]; rfl))
        choose y hy using fun i => (C.kernel _).mp (congrFun h i)
        have he : w = C.π • y := funext hy
        rw [he,map_smul] at hw
        obtain ⟨v,hv⟩ := ih y (D.tower.regular D.compatible (hw.trans (smul_zero C.π).symm))
        exact ⟨v,by rw [he,hv,pow_succ',MulAction.mul_smul]⟩
    funext i
    apply C.uniformizer.separated C.ρ ((C.kernel _).mpr (dvd_refl _))
    intro n
    obtain ⟨v,hv⟩ := div n x hx
    exact ⟨v i,congrFun hv i⟩
  exact ⟨LinearEquiv.ofBijective E ⟨inj,onto⟩,extendBasis_apply b f F₀,hf⟩

theorem twisted_columns (e : (Two → J) ≃ₗ[J] D.T)
    (he : ∀ x, e (f ∘ x) = F₀ (b x))
    (z : Γ →* J) (act : ∀ g t, D.action g (F₀ t) = z g • F₀ (L g t)) (g : Γ) :
    D.frameMatrix e g = z g • baseMatrices L b f g := by
  have one (j : Two) : Pi.single j (1 : J) = f ∘ Pi.single j (1 : R) := by
    funext i
    by_cases h : i = j <;> simp [Pi.single_apply,h]
  apply Matrix.ext
  intro i j
  change e.symm (D.action g (e (Pi.single j 1))) i = z g * f (b.symm (L g (b (Pi.single j 1))) i)
  rw [one,he,act,← b.apply_symm_apply (L g (b (Pi.single j 1))),← he,map_smul,
    e.symm_apply_apply,b.symm_apply_apply]
  rfl


include alt in
/-- The same basis realizes the twisted matrix and the required determinant
property, and has the specified residual coordinates. -/
theorem weil_frame [IsDomain R] (nz : ∃ x y, P x y ≠ 0) (d : Γ →* R)
    (equiv : ∀ g x y, P (L g x) (L g y) = d g * P x y)
    (fixed : ∀ x, star (f x) = f x)
    (first : ∀ i, D.tower.t 1 (F₀ (b (Pi.single i 1))) =
      (D.first (Pi.single i 1)).val)
    (z : Γ →* J) (unitary : ∀ g, z g * star (z g) = 1)
    (act : ∀ g t, D.action g (F₀ t) = z g • F₀ (L g t)) :
    ∃ e : (Two → J) ≃ₗ[J] D.T,
      (∀ g, D.frameMatrix e g = z g • baseMatrices L b f g) ∧
      HasDet (D.frameMatrix e) (f.toMonoidHom.comp d) ∧
      (∀ g x, e (D.frameMatrix e g *ᵥ x) = D.action g (e x)) ∧
      (∀ x, e (f ∘ x) = F₀ (b x)) ∧
      (∀ x, D.tower.t 1 (e x) = (D.first (C.ρ ∘ x)).val) := by
  obtain ⟨e,he,hfirst⟩ := adapted_frame b f D F₀ first
  have eq := twisted_columns b L f D F₀ e he z act
  refine ⟨e,eq,?_,?_,he,hfirst⟩
  · intro g
    refine ⟨z g,baseMatrices L b f g,unitary g,fun i j => fixed (matrices L b g i j),eq g,?_⟩
    change f (d g) = _
    rw [weil_determinant b L P alt nz d equiv g,map_sub,map_mul,map_mul]
    rfl
  · intro g x
    change e (actionColumns D.action e g *ᵥ x) = _
    rw [actionColumns_apply,e.apply_symm_apply]

end Weil

section Division
variable {J k A : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  [IsDomain J] {p a nS : ℕ} {C : Cyclo.Data J k nS} [AddCommGroup A] [Module C.order A]
  {Γ E R T : Type*} [Group Γ] [AddCommGroup E] [CommRing R]
  [AddCommGroup T] [Module R T]
  {M : Γ →* AddMonoid.End A} {N : Γ → Filter Γ}
  {H : Γ →* AddMonoid.End E} {L : Γ →* Module.End R T}
  (D : Points C p a M N)
  (w : C.order) (hw : C.uniformInOrder * w = p)

include hw in
theorem p_at (n : ℕ) (x : D.T) :
    D.O.atLevel (n+1) (p • x) = w • D.O.atLevel n x := by
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul C.order,← hw,mul_smul,smul_comm]
  exact congrArg (fun t : A => w • t) (x.property.2 n)

variable (f : R →+* J) (digits : Digits (p : R))

include hw digits in
theorem scalar_forced (F : T →+ D.T) (r : R) (x : T) :
    F (r • x) = f r • F x := by
  apply Subtype.ext
  funext n
  change D.O.atLevel n (F (r • x)) = D.O.atLevel n (f r • F x)
  induction n generalizing r with
  | zero => exact (F (r • x)).property.1.trans (f r • F x).property.1.symm
  | succ n ih =>
    obtain ⟨i,t,rfl⟩ := digits r
    rw [map_add f,map_intCast,map_mul f,map_natCast,add_smul,add_smul,mul_smul,mul_smul,
      Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul,map_add F,map_zsmul,map_nsmul,map_add,map_add,
      p_at D w hw,p_at D w hw,ih]


variable (W : Tower (p : R) L N H) (phi : ∀ x, W.φ x = p • x) (j : E →+ A)

def divisionMap : T →+ D.T where
  toFun x := ⟨fun n => w ^ n • j (W.t n x),
    by
      have z := W.killed 0 x
      rw [pow_zero] at z
      change W.t 0 x = 0 at z
      dsimp only
      rw [z,map_zero,smul_zero],
    fun n => by
      have d := W.step n x
      rw [phi] at d
      change C.uniformInOrder • w ^ (n+1) • j (W.t (n+1) x) = w ^ n • j (W.t n x)
      rw [← d,map_nsmul,← Nat.cast_smul_eq_nsmul C.order,← hw,pow_succ,
        mul_smul,smul_comm C.uniformInOrder (w ^ n),mul_smul]⟩
  map_add' x y := Subtype.ext (funext fun n => by
    change w ^ n • j (W.t n (x+y)) = w ^ n • j (W.t n x) + w ^ n • j (W.t n y)
    rw [map_add,map_add,smul_add])
  map_zero' := Subtype.ext (funext fun n => by
    change w ^ n • j (W.t n 0) = 0
    rw [map_zero,map_zero,smul_zero])

def divisionLinear : T →ₛₗ[f] D.T where
  __ := divisionMap D w hw W phi j
  map_smul' := scalar_forced D w hw f digits _


end Division

section Transport
variable {Γ : Type*} [Group Γ]
  {J k A : Type} [CommRing J] [StarRing J] [Field k] [Finite k] [IsDomain J]
  {p exp nS : ℕ} [NeZero nS] {C : Cyclo.Data J k nS}
  [AddCommGroup A] [Module C.order A]
  {N : Γ → Filter Γ} {M : Γ →* AddMonoid.End A}
  (D : Points C p exp M N)
  (χ : Additive Γ →+ Fin nS) (lc : LC₁ N (fun g => χ (ofMul g)))

def pointTwist : Γ →* AddMonoid.End A where
  toFun g := pointScalar C χ g • M g
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' g h := by
    rw [map_mul,map_mul]
    apply AddMonoidHom.ext
    intro x
    change (pointScalar C χ g * pointScalar C χ h) • M g (M h x) =
      pointScalar C χ g • M g (pointScalar C χ h • M h x)
    rw [C.commute_order _ (D.commute _),mul_smul]

theorem pointTwist_apply (g : Γ) (x : A) :
    pointTwist D χ g x = C.rootInOrder ^ (-(χ (ofMul g))).val • M g x := rfl

def pointData : Points C p exp (pointTwist D χ) N where
  prime := D.prime
  order := D.order
  primitive := D.primitive
  size := D.size
  complete := D.complete
  first := D.first
  divisible := D.divisible
  commute g x := by rw [pointTwist_apply,pointTwist_apply,D.commute,smul_comm]
  orbit x g := by
    refine ((lc g).and (D.orbit x g)).mono ?_
    rintro h ⟨ch,pt⟩
    dsimp only at ch pt ⊢
    rw [pointTwist_apply,pointTwist_apply,ch,pt]

theorem first_fixed (g : Γ) (x : Two → k) :
    pointTwist D χ g (D.first x).val = M g (D.first x).val := by
  have hx : C.rootInOrder • (D.first x).val = (D.first x).val := by
    have h : (C.rootInOrder - 1) • (D.first x).val = 0 := (D.first x).property
    rw [sub_smul,one_smul,sub_eq_zero] at h
    exact h
  rw [pointTwist_apply,← C.commute_order _ (D.commute g)]
  suffices s : ∀ n : ℕ, C.rootInOrder ^ n • (D.first x).val = (D.first x).val by rw [s]
  intro n
  induction n with
  | zero => rw [pow_zero,one_smul]
  | succ n ih => rw [pow_succ',mul_smul,ih,hx]

theorem twist_action (g : Γ) (x : D.T) :
    (pointData D χ lc).action g x = negative C χ g • D.action g x := by
  apply Subtype.ext
  funext n
  have hz : negative C χ g = D.O.f (C.rootInOrder ^ (-(χ (ofMul g))).val) := by
    rw [map_pow]
    rfl
  rw [hz,D.O.scalar_order]
  rfl

omit [NeZero nS] in
theorem point_power (n : ℕ) (x : A) :
    ((D.O.isogeny A + 1)^n) x = C.rootInOrder ^ n • x := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_smul]
    change (C.rootInOrder - 1) • (((D.O.isogeny A + 1)^n) x) +
        ((D.O.isogeny A + 1)^n) x = _
    rw [sub_smul,one_smul,sub_add_cancel,ih]

omit [NeZero nS] in
theorem point_root : (D.O.isogeny A + 1)^nS = 1 := by
  have h : C.rootInOrder ^ nS = 1 := by
    apply C.order.subtype_injective
    rw [map_pow,map_one]
    exact C.root
  apply AddMonoidHom.ext
  intro x
  rw [point_power,h,one_smul]
  rfl

variable {ι : Type*} [Fintype ι] (ψ : ι → Additive Γ →+ Fin nS) (e : ι → Fin nS)

theorem point_switch (g : Γ) (x : A) :
    Away.operators (point_root D) e (ν ψ g) (pointTwist D χ g x) =
      pointTwist D (total χ ψ e) g x := by
  let t := (∑ i, (ν ψ g).toAdd i * e i).val
  change ((D.O.isogeny A + 1)^t) (pointScalar C χ g • M g x) =
      pointScalar C (total χ ψ e) g • M g x
  rw [point_power,← mul_smul]
  have h : C.rootInOrder ^ t * pointScalar C χ g = pointScalar C (total χ ψ e) g := by
    apply C.order.subtype_injective
    rw [map_mul C.order.subtype,map_pow C.order.subtype]
    exact scalar_total C χ ψ e g
  rw [h]

open Matrix in
theorem point_total
    (a : Γ →* Matrix Two Two J) (E : (Two → J) ≃ₗ[J] D.T)
    (act : ∀ g x, E (a g *ᵥ x) = (pointData D χ lc).action g (E x))
    (m : ℕ) (g : Γ)
    (x : primaryGroup ((pointData D χ lc).frameAt_compatible E a act)) :
    let c := (pointData D χ lc).frameAt_compatible E a act
    ((geometricLayers c (atLevel C a (ν ψ) m)
      (atResidue C a)).twisted (character C.root e) g x).val =
    pointTwist D (total χ ψ e) g x.val := by
  let c := (pointData D χ lc).frameAt_compatible E a act
  have sc : ∀ y : primaryGroup c, (C.π • y).val = D.O.isogeny A y.val :=
    scalar_phi c
  refine Eq.trans ?_ (point_switch D χ ψ e g x.val)
  exact Away.operator_scalar (point_root D) e C.root rfl (primaryGroup c).subtype
    sc (ν ψ g) (primaryAction c g x)

end Transport


end ECPoints.PrimePowerSwitch
