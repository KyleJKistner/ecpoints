import Selmer.GeoFrame

/-!
# An adapted integral frame from an untwisted Weil lattice

Start with an untwisted rank two lattice carrying a nonzero alternating
form with a prescribed multiplier. Extend its basis by a semilinear
comparison with the twisted division tower. Agreement on the first
kernel suffices for this comparison to give an integral frame. The
star-fixed part of its matrix and the multiplier then satisfy HasDet.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame
open Matrix KummerPreimage

variable {R T Γ : Type*} [CommRing R] [AddCommGroup T] [Module R T] [Group Γ]
  (b : (Two → R) ≃ₗ[R] T) (L : Γ →* Module.End R T)
  (P : T →ₗ[R] T →ₗ[R] R) (alt : ∀ x, P x x = 0)

theorem expand_two (x : Two → R) :
    b x = x 0 • b (Pi.single 0 1) + x 1 • b (Pi.single 1 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  apply congrArg b
  funext i
  fin_cases i <;> simp [Pi.single_apply]

include alt in
theorem alternating_coordinates (x y : Two → R) :
    P (b x) (b y) = (x 0 * y 1 - x 1 * y 0) * P (b (Pi.single 0 1)) (b (Pi.single 1 1)) := by
  have skew (u v : T) : P v u = -P u v := by
    have h := alt (u+v)
    rw [map_add P,LinearMap.add_apply,map_add,map_add,alt,alt,zero_add,add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  rw [expand_two b x,expand_two b y]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,alt,smul_eq_mul]
  rw [skew (b (Pi.single 0 1)) (b (Pi.single 1 1))]
  ring

include alt in
theorem weil_determinant [IsDomain R] (nz : ∃ x y, P x y ≠ 0) (d : Γ →* R)
    (equiv : ∀ g x y, P (L g x) (L g y) = d g * P x y) (g : Γ) :
    d g = matrices L b g 0 0 * matrices L b g 1 1 -
      matrices L b g 0 1 * matrices L b g 1 0 := by
  have h : P (b (Pi.single 0 1)) (b (Pi.single 1 1)) ≠ 0 := by
    obtain ⟨x,y,hxy⟩ := nz
    intro hz
    apply hxy
    have e := alternating_coordinates b P alt (b.symm x) (b.symm y)
    rw [b.apply_symm_apply,b.apply_symm_apply,hz,mul_zero] at e
    exact e
  apply mul_right_cancel₀ h
  have e := alternating_coordinates b P alt (b.symm (L g (b (Pi.single 0 1))))
    (b.symm (L g (b (Pi.single 1 1))))
  rw [b.apply_symm_apply,b.apply_symm_apply,equiv] at e
  rw [mul_comm (matrices L b g 0 1)]
  exact e

variable {J : Type} [CommRing J] (f : R →+* J)
  {Y : Type*} [AddCommGroup Y] [Module J Y] (F : T →ₛₗ[f] Y)

def extendBasis : (Two → J) →ₗ[J] Y :=
  Fintype.linearCombination J (fun i => F (b (Pi.single i 1)))

theorem extendBasis_apply (x : Two → R) : extendBasis b f F (f ∘ x) = F (b x) := by
  rw [extendBasis,Fintype.linearCombination_apply,Fin.sum_univ_two,expand_two b x,
    map_add,map_smulₛₗ,map_smulₛₗ]
  rfl


variable [StarRing J] {k A : Type} [Field k] [Finite k]
  {p : ℕ} {C : Cyclo.Data J k p}
  [AddCommGroup A] [Module C.order A]
  {N : Γ → Filter Γ} {M : Γ →* AddMonoid.End A}
  (D : C.Geometric M N Two) (F₀ : T →ₛₗ[f] D.T)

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

end Selmer.SwitchRing.Frame

#print axioms Selmer.SwitchRing.Frame.weil_determinant
#print axioms Selmer.SwitchRing.Frame.adapted_frame
#print axioms Selmer.SwitchRing.Frame.twisted_columns
#print axioms Selmer.SwitchRing.Frame.weil_frame
