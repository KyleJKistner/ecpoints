import PrimitiveCoefficient

/-!
# A signed integral frame on actual primitive tuples

The ordinary point action and the finite Weil forms are the inputs.
The induced semilinear map sends a p-division sequence to a compatible
cyclotomic sequence. Its residual columns determine the required frame.
-/

set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch

open Selmer Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
  Selmer.KummerPreimage Selmer.KummerPreimage.Tower Primitive Additive Normalize
open Matrix hiding mul_smul

variable {J k E : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  [IsDomain J] [AddCommGroup E] {Γ R : Type*} [Group Γ] [CommRing R]
  {p a N : ℕ} [NeZero N] (C : Cyclo.Data J k N) {ρ : R →+* k}
  {H : Γ →* AddMonoid.End E} {F : Γ → Filter Γ} (D₀ : TateData p ρ H F)
  (hN : N = p^(a+1)) (primitive : IsPrimitiveRoot C.u N) (complete : Complete C.π)

set_option maxHeartbeats 1200000 in
def tupleOrder (E' : Type) [AddCommGroup E'] : Module C.order (Core p (p^a) N E') :=
  orderModule C D₀.prime hN primitive (spin p (p^a) N E') (spin_rel (N := N) (E := E') p (p^a))

omit [Finite k] in
set_option maxHeartbeats 1200000 in
theorem tupleOrder_spec (x : Core p (p^a) N E) :
    letI := tupleOrder C D₀ hN primitive E
    C.rootInOrder • x = spin p (p^a) N E x :=
  order_root C D₀.prime hN primitive (spin p (p^a) N E) (spin_rel (N := N) (E := E) p (p^a)) x

section Realization

variable [Module C.order (Core p (p^a) N E)]
  (rot : ∀ x : Core p (p^a) N E, C.rootInOrder • x = spin p (p^a) N E x)

omit [NeZero N] in
theorem length_eq (h : N = p^(a+1)) : N = p^a*p := h.trans (pow_succ _ _)

include rot in
omit [Finite k] [IsDomain J] in
theorem weight_spec (x : Core p (p^a) N E) :
    weight p (p^a) C.rootInOrder • x = weight p (p^a) (spin p (p^a) N E) x := by
  have he (n : ℕ) : C.rootInOrder ^ n • x = (spin p (p^a) N E ^ n) x := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_smul,rot,ih]; rfl
  simp only [weight,geom,neg_smul,Finset.sum_smul,end_neg,end_sum,he]

include hN primitive D₀ in
omit [Finite k] [NeZero N] [Module C.order (Core p (p^a) N E)] in
theorem factor_mul :
    C.uniformInOrder * weight p (p^a) C.rootInOrder = (p : C.order) := by
  rw [Cyclo.Data.uniformInOrder,weight_left,relation C D₀.prime hN primitive,sub_zero]

include rot in
theorem phi_is_spin (x : Core p (p^a) N E) :
    (powerOrder C D₀.prime hN primitive D₀.size).isogeny _ x =
      (spin p (p^a) N E - 1) x := by
  change (C.rootInOrder - 1) • x = _
  rw [sub_smul,rot,one_smul]; rfl

def identify :
    (p : AddMonoid.End E).ker ≃+
      ((powerOrder C D₀.prime hN primitive D₀.size).isogeny (Core p (p^a) N E)).ker :=
  diagonal.trans {
    toFun := fun x => ⟨x.val, by
      rw [AddMonoidHom.mem_ker,phi_is_spin C D₀ hN primitive rot]; exact x.property⟩
    invFun := fun x => ⟨x.val, by
      rw [AddMonoidHom.mem_ker,← phi_is_spin C D₀ hN primitive rot]; exact x.property⟩
    map_add' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def plain : Points C p a (plainAction H p (p^a) N) F where
  prime := D₀.prime
  order := hN
  primitive := primitive
  size := D₀.size
  complete := complete
  commute := fun g x => by rw [rot,rot]; rfl
  orbit := plain_orbit H D₀.orbit
  divisible := by
    letI : NeZero p := ⟨D₀.prime.ne_zero⟩
    exact divisible (length_eq hN) D₀.divisible
  first := D₀.first.trans (identify C D₀ hN primitive rot)

variable (f : R →+* J)

def ordinaryMap : D₀.T →ₛₗ[f] (plain C D₀ hN primitive complete rot).T :=
  divisionLinear (plain C D₀ hN primitive complete rot) _ (factor_mul C D₀ hN primitive)
    f D₀.digits D₀.tower D₀.phi (embed (length_eq hN))

theorem ordinary_value (x : D₀.T) (n : ℕ) :
    (ordinaryMap C D₀ hN primitive complete rot f x).val n =
      weight p (p^a) C.rootInOrder ^ n • embed (length_eq hN) (D₀.tower.t n x) := rfl

theorem ordinary_first (i : Two) :
    (ordinaryMap C D₀ hN primitive complete rot f (D₀.basis (Pi.single i 1))).val 1 =
      ((plain C D₀ hN primitive complete rot).first (Pi.single i 1)).val := by
  rw [ordinary_value,pow_one,D₀.first_basis,weight_spec C rot]
  apply Subtype.ext
  funext j
  have h : p • (D₀.first (Pi.single i 1)).val = 0 := by
    rw [← AddMonoid.End.natCast_apply]
    exact (D₀.first (Pi.single i 1)).property
  exact first_column (length_eq hN) _ h j

theorem ordinary_action (g : Γ) (x : D₀.T) :
    (plain C D₀ hN primitive complete rot).action g
      (ordinaryMap C D₀ hN primitive complete rot f x) =
    ordinaryMap C D₀ hN primitive complete rot f (D₀.action g x) := by
  apply Subtype.ext
  funext n
  change plainAction H p (p^a) N g ((ordinaryMap C D₀ hN primitive complete rot f x).val n) = _
  rw [ordinary_value,ordinary_value,C.commute_order _
      ((plain C D₀ hN primitive complete rot).commute g),plain_embed,D₀.tower.act]

variable (χ : Additive Γ →+ Fin N) (lc : LC₁ F (fun g => χ (ofMul g)))

theorem signed_coordinate (g : Γ) (x : Core p (p^a) N E) (i : Fin N) :
    (pointTwist (plain C D₀ hN primitive complete rot) χ g x).val i =
      H g (x.val (i - χ (ofMul g))) := by
  have he (n : ℕ) (z : Core p (p^a) N E) :
      C.rootInOrder ^ n • z = (spin p (p^a) N E ^ n) z := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih => rw [pow_succ',pow_succ',mul_smul,rot,ih]; rfl
  rw [pointTwist_apply,he,spin_power,shift_apply,Fin.cast_val_eq_self,sub_eq_add_neg]
  rfl

variable {ι : Type*} [Fintype ι] (ψ : ι → Additive Γ →+ Fin N)

set_option maxHeartbeats 3000000 in
theorem transport
    (B : Γ →* Matrix Two Two J)
    (e : (Two → J) ≃ₗ[J] (plain C D₀ hN primitive complete rot).T)
    (act : ∀ g x, e (B g *ᵥ x) =
      (pointData (plain C D₀ hN primitive complete rot) χ lc).action g (e x))
    (t : ι → Fin N) (m : ℕ) (g : Γ)
    (x : primaryGroup
      ((pointData (plain C D₀ hN primitive complete rot) χ lc).frameAt_compatible e B act)) :
    let c := (pointData (plain C D₀ hN primitive complete rot) χ lc).frameAt_compatible e B act
    let y := ((geometricLayers c (atLevel C B (ν ψ) m)
      (atResidue C B)).twisted (character C.root t) g x).val
    (∀ i : Fin N, y.val i = H g (x.val.val (i - total χ ψ t (ofMul g)))) ∧
    ∀ {X : Type} [MulAction Γ X] (x₀ : X)
      (trans : ∀ z, ∃ h : Γ, h • x₀ = z)
      (stable : ∀ h : Γ, h • x₀ = x₀ ↔ total χ ψ t (ofMul h) = 0)
      (onto : Function.Surjective (total χ ψ t)),
      let q := orbitIndex (total χ ψ t) x₀ trans stable onto
      ∀ z, y.val (q z) = H g (x.val.val (q (g⁻¹ • z))) := by
  intro c y
  have eq (i : Fin N) : y.val i = H g (x.val.val (i - total χ ψ t (ofMul g))) :=
    (congrArg (fun z : Core p (p^a) N E => z.val i)
      (point_total (plain C D₀ hN primitive complete rot) χ lc ψ t B e act m g x)).trans
    (signed_coordinate C D₀ hN primitive complete rot (total χ ψ t) g x.val i)
  refine ⟨eq,?_⟩
  intro X _ x₀ trans stable onto q z
  rw [eq]
  unfold q
  rw [orbitIndex_inverse]

set_option maxHeartbeats 4000000 in
theorem comparison (d : Γ →* R) (P : D₀.WeilLevels d) :
    let D := pointData (plain C D₀ hN primitive complete rot) χ lc
    let b := baseline C χ (baseMatrices D₀.action D₀.basis f)
    ∃ e : (Two → J) ≃ₗ[J] D.T,
      D.frameMatrix e = b ∧
      HasDet b (f.toMonoidHom.comp d) ∧
      (∀ g x, e (b g *ᵥ x) = D.action g (e x)) ∧
      (∀ x, e (f ∘ x) = ordinaryMap C D₀ hN primitive complete rot f (D₀.basis x)) ∧
      (∀ x, D.tower.t 1 (e x) = (D.first (C.ρ ∘ x)).val) := by
  letI := D₀.domain
  intro D b
  let j := ordinaryMap C D₀ hN primitive complete rot f
  have act (g : Γ) (x : D₀.T) : D.action g (j x) = negative C χ g • j (D₀.action g x) := by
    unfold D j
    rw [twist_action,ordinary_action]
  have hf (i : Two) : D.tower.t 1 (j (D₀.basis (Pi.single i 1))) =
      (D.first (Pi.single i 1)).val := ordinary_first C D₀ hN primitive complete rot f i
  obtain ⟨e,he,det,eq,h,first⟩ := weil_frame D₀.basis D₀.action P.integral P.alternating
    f D j P.nonzero d P.equivariant (star_fixed C D₀ f) hf
    (negative C χ) (negative_unitary C χ) act
  have hm : D.frameMatrix e = b := baseline_eq C χ (baseMatrices D₀.action D₀.basis f) he
  rw [hm] at det eq
  exact ⟨e,hm,det,eq,h,first⟩

end Realization
end ECPoints.PrimePowerSwitch
