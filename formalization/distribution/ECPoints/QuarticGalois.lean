import ECPoints.QuarticFamily
import ECPoints.QuarticSymmetric

/-!
# The full symmetric group for each line in the congruence family
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ECPoints.Lines.Line
open Polynomial Module PadicInt
variable (l : Line)

theorem only_root (x : l.K) (hx : aeval x (l.poly ℚ) = 0) : x = l.theta := by
  obtain ⟨f,hf⟩ := l.unique_eleven
  have eq := DFunLike.congr_fun (hf (f.comp (AdjoinRoot.liftHom _ x hx))) l.theta
  apply f.injective
  rw [AlgHom.comp_apply,theta,AdjoinRoot.liftHom_root] at eq
  exact eq

theorem two_five :
    ∃ a b : ℤ_[5], l.value a = 0 ∧ l.value b = 0 ∧ b ≠ a ∧
      ∀ x : ℚ_[5], l.value x = 0 → x = (a:ℚ_[5]) ∨ x = (b:ℚ_[5]) := by
  obtain ⟨s,t,u,v⟩ := l.reductions (by decide : (715:ZMod 5) = 0)
  obtain ⟨a,ha,ra,ua⟩ := l.lift_unique (p := 5) 2
    (by rw [value,s,t,u,v]; decide) (by rw [deriv,s,t,u]; decide)
  obtain ⟨b,hb,rb,ub⟩ := l.lift_unique (p := 5) 3
    (by rw [value,s,t,u,v]; decide) (by rw [deriv,s,t,u]; decide)
  refine ⟨a,b,ha,hb,?_,?_⟩
  · intro e
    rw [e,ra] at rb
    exact (by decide : ((2:ℕ):ZMod 5) ≠ ((3:ℕ):ZMod 5)) rb
  intro x hx
  have hint : IsIntegral ℤ_[5] x := by
    exact ⟨l.poly _,l.monic _,by rw [eval₂_eq_eval_map,l.poly_map,l.eval]; exact hx⟩
  obtain ⟨w,hw⟩ := (isIntegrallyClosed_iff ℚ_[5]).mp (inferInstance : IsIntegrallyClosed ℤ_[5]) hint
  have e : l.value w = 0 := by
    apply (IsFractionRing.injective ℤ_[5] ℚ_[5])
    rw [l.value_map,hw,hx,map_zero]
  have two : ∀ z : ZMod 5, l.value z = 0 → z = ((2:ℕ):ZMod 5) ∨ z = ((3:ℕ):ZMod 5) := by
    simp only [value,s,t,u,v]
    decide +kernel
  rw [← hw]
  rcases two (toZMod w) (by rw [← l.value_map,e,map_zero]) with h|h
  · rw [ua w e h]
    exact Or.inl rfl
  · rw [ub w e h]
    exact Or.inr rfl

theorem nonsplit : ¬ (l.poly ℚ).Splits (algebraMap ℚ ℚ_[5]) := by
  classical
  intro hs
  obtain ⟨a,b,_,_,_,h⟩ := l.two_five
  let R := (l.poly ℚ).rootSet ℚ_[5]
  have dich (x : R) : x.val = (a:ℚ_[5]) ∨ x.val = (b:ℚ_[5]) :=
    h x.val (by rw [← l.ae]; exact (mem_rootSet.mp x.property).2)
  let which (x : R) : Bool := decide (x.val = (a:ℚ_[5]))
  have inj : Function.Injective which := by
    intro x y e
    have eq : x.val = (a:ℚ_[5]) ↔ y.val = (a:ℚ_[5]) := by
      unfold which at e
      exact ⟨fun h => of_decide_eq_true (e.symm.trans (decide_eq_true h)),
        fun h => of_decide_eq_true (e.trans (decide_eq_true h))⟩
    apply Subtype.ext
    rcases dich x with hx|hx
    · exact hx.trans (eq.mp hx).symm
    rcases dich y with hy|hy
    · exact (eq.mpr hy).trans hy.symm
    exact hx.trans hy.symm
  have hc := Fintype.card_le_of_injective which inj
  unfold R at hc
  rw [card_rootSet_eq_natDegree l.irreducible.separable hs,l.degree,Fintype.card_bool] at hc
  omega

theorem lower : 24 ≤ finrank ℚ (l.poly ℚ).SplittingField := by
  let S := (l.poly ℚ).SplittingField
  have hs := IsSplittingField.splits S (l.poly ℚ)
  have dn : (l.poly ℚ).degree ≠ 0 :=
    ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [l.degree]; decide))
  let r := rootOfSplits _ hs dn
  have hr : aeval r (l.poly ℚ) = 0 := map_rootOfSplits _ hs dn
  let i := AdjoinRoot.liftHom _ r hr
  obtain ⟨a,b,ha,hb,ne,_⟩ := l.two_five
  obtain ⟨j,hj⟩ := l.lift_embedding ha
  apply Symmetric.lower l.irreducible (l.degree _) (a := l.theta) _ l.only_root
    l.degree_four i hs j (b := (b:ℚ_[5])) _ _ l.nonsplit
  · rw [l.ae,l.theta_root]
  · rw [l.ae,← PadicInt.algebraMap_apply,← l.value_map,hb,map_zero]
  · rw [hj]
    exact fun e => ne (PadicInt.ext e)

/-- The natural Galois action is every permutation of the four roots. -/
theorem full_symmetric :
    let p := l.poly ℚ
    letI : Fact (p.Splits (algebraMap ℚ p.SplittingField)) :=
      ⟨IsSplittingField.splits _ _⟩
    Function.Bijective (Gal.galActionHom p p.SplittingField) :=
  Symmetric.symmetric l.irreducible (l.degree _) l.lower

end ECPoints.Lines.Line
#print axioms ECPoints.Lines.Line.full_symmetric
