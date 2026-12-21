import LocalPower
import Selmer.GeoRankOrder

/-!
# The local index at prime-power order

For an order N = p^(a+1) primitive tuple, the lattice consists of h = p^a
blocks of p−1 coordinates. Hence its additive rank parameter at p is h,
whereas the cyclotomic rank of the residual positive is one. We apply the
prime-power ramification theorem in the uncompleted order itself.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ECPoints.Global.PowerLocal
open Selmer KummerPreimage KummerControl SwitchRing ResidualRows Index

variable {J k : Type} [CommRing J] [StarRing J] [Field k] [IsDomain J]
  {p a n : ℕ} (C : Cyclo.Data J k n) (hp : Irreducible p)
  (h : n = p ^ (a+1)) (primitive : IsPrimitiveRoot C.u n)

include hp h primitive in
theorem order_associated :
    Associated (C.uniformInOrder ^ n.totient) (p : C.order) :=
  PrimePowerSwitch.ramification hp h
    (show IsPrimitiveRoot C.rootInOrder n from
      IsPrimitiveRoot.of_map_of_injective (f := C.order.subtype) primitive C.order.subtype_injective)

variable {G A T : Type} [Group G] [AddCommGroup A] [AddCommGroup T] [Module J T]
  {N : G → Filter G} {M : G →* AddMonoid.End A} {L : G →* Module.End J T}
  [Module C.order A] (W : Tower C.π L N M) (scalar : ∀ x, W.φ x = C.uniformInOrder • x)

include hp h primitive scalar in
theorem order_ramified :
    ∃ u : rational M ≃+ rational M, ∀ x, W.isogeny n.totient x = p • u x := by
  have lin (g : G) (s : C.order) (x : A) : M g (s • x) = s • M g x := by
    refine C.commute_order (M g) ?_ s x
    intro y
    have e : C.rootInOrder = C.uniformInOrder + 1 := (sub_add_cancel _ _).symm
    rw [e,add_smul,add_smul,one_smul,one_smul,map_add,← scalar,← scalar,W.commute]
  obtain ⟨u,hu⟩ := (order_associated C hp h primitive).symm
  let act (s : C.order) (x : rational M) : rational M :=
    ⟨s • x.val,fun g => by rw [lin,x.property g]⟩
  let v : rational M ≃+ rational M := {
    toFun := act u
    invFun := act ↑u⁻¹
    left_inv := fun x => Subtype.ext (show (↑u⁻¹ : C.order) • (u : C.order) • x.val = x.val by
      rw [← mul_smul,Units.inv_mul,one_smul])
    right_inv := fun x => Subtype.ext (show (u : C.order) • (↑u⁻¹ : C.order) • x.val = x.val by
      rw [← mul_smul,Units.mul_inv,one_smul])
    map_add' _ _ := Subtype.ext (smul_add _ _ _) }
  refine ⟨v,fun x => Subtype.ext ?_⟩
  change (W.φ ^ n.totient) x.val = p • ((u : C.order) • x.val)
  rw [C.order_isogeny W scalar,← hu,mul_smul,Nat.cast_smul_eq_nsmul]


section Abstract
variable {R V F H : Type*} [Group H] [AddCommGroup V] [CommRing R]
    [AddCommGroup F] [Module R F] {π : R} {U : H →* AddMonoid.End V}
    {L₀ : H →* Module.End R F} {O : H → Filter H}
    (Y : Tower π L₀ O U) {b e d : ℕ} (he : 0 < e)
    (ram : ∃ u : rational U ≃+ rational U, ∀ x, Y.isogeny e x = p • u x)
    (V₀ : PointLattice (rational U) p (b*d)) (hb : e = (p-1)*b)
    (hp' : 1 < p)

include ram in
theorem isogeny_powers (i : ℕ) :
    ∃ u : rational U ≃+ rational U, ∀ x, Y.isogeny (e*i) x = (p ^ i) • u x := by
  obtain ⟨u,hu⟩ := ram
  induction i with
  | zero =>
    refine ⟨AddEquiv.refl _,fun x => ?_⟩
    rw [mul_zero,pow_zero,one_smul]
    exact Subtype.ext (show (Y.φ ^ 0) x.val = x.val by rw [pow_zero]; rfl)
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨u.trans v,fun x => ?_⟩
    rw [Nat.mul_succ,Y.isogeny_add,hv,hu,map_nsmul,pow_succ,mul_smul]
    rfl

include ram V₀ hb in
theorem quotient_card (i : ℕ) : Nat.card (Y.quotient (e*i)) =
    p ^ (e*d*i) * Nat.card (↑(p ^ i) : AddMonoid.End (rational U)).ker := by
  obtain ⟨u,hu⟩ := isogeny_powers Y ram i
  have heq : (Y.isogeny (e*i)).range = (↑(p ^ i) : AddMonoid.End (rational U)).range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨u x,(hu x).symm⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨u.symm y,by rw [hu,u.apply_symm_apply]; rfl⟩
  unfold Tower.quotient
  rw [heq,hb,mul_assoc (p-1) b d]
  exact V₀.point_index i


include he ram V₀ in
theorem fixedFinite : Y.FixedFinite := by
  apply (V₀.finite_primary.image (fun x => x.val)).subset
  rintro x ⟨hx,i,hi⟩
  let y : rational U := ⟨x,hx⟩
  refine ⟨y,⟨i,?_⟩,rfl⟩
  obtain ⟨u,hu⟩ := isogeny_powers Y ram i
  apply u.injective
  rw [map_nsmul,map_zero,← hu]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left i he)
  rw [hj,add_comm,Y.isogeny_add,show Y.isogeny i y = 0 from Subtype.ext hi,map_zero]

include he ram V₀ hb hp' in
theorem finiteFirst : Finite (Y.quotient 1) := by
  have pos : 0 < Nat.card (Y.quotient (e*1)) := by
    rw [quotient_card Y ram V₀ hb]
    exact Nat.mul_pos (pow_pos (by omega) _) (V₀.ker_pos _)
  have := (Nat.card_pos_iff.mp pos).2
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e*1 by omega)
  let r := QuotientAddGroup.lift (Y.isogeny (e*1)).range (Y.project 1) (by
    rintro _ ⟨x,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨Y.isogeny i x,by rw [hi,Y.isogeny_add]⟩)
  exact Finite.of_surjective r (by
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    exact ⟨Y.project _ x,rfl⟩)

variable {Y} {Z : Type*} [AddCommGroup Z] [Module R Z]
  {L₁ : H →* Module.End R Z}
  {ι : Embedding L₁ U} {P : Y.Points ι} (Δ : P.Decomposition)

include he ram V₀ hb hp' in
theorem freeRank (residue : index (multiply π) = p) : Fintype.card Δ.U = d := by
  obtain ⟨b₀,hb₀⟩ := V₀.stable
  let i := max b₀ Δ.threshold
  have large : Δ.threshold ≤ e*i := (le_max_right _ _).trans (Nat.le_mul_of_pos_left _ he)
  have size := quotient_card Y ram V₀ hb i
  have next := quotient_card Y ram V₀ hb (i+1)
  have stable := hb₀ i (le_max_left _ _)
  rw [stable,Nat.mul_succ,Nat.mul_succ,pow_add,mul_right_comm,← size] at next
  have positive : 0 < Nat.card (Y.quotient (e*i)) := by
    rw [size]
    exact Nat.mul_pos (pow_pos (by omega) _) (V₀.ker_pos _)
  have calc_size := Δ.quotient_growth large e
  rw [residue] at calc_size
  have h := Nat.eq_of_mul_eq_mul_left positive (calc_size.symm.trans next)
  exact Nat.eq_of_mul_eq_mul_left he (Nat.pow_right_injective hp' h)

end Abstract
end ECPoints.Global.PowerLocal

#print axioms ECPoints.Global.PowerLocal.order_ramified
#print axioms ECPoints.Global.PowerLocal.fixedFinite
#print axioms ECPoints.Global.PowerLocal.finiteFirst
#print axioms ECPoints.Global.PowerLocal.freeRank
