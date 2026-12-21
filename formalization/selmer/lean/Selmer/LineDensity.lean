import Selmer.LinePlaces

/-!
# Width counts over a cyclotomic level

Every nonzero shear has as many lifts as the identity in the linear
image. This calculation works in the full recording group, including
any auxiliary kernel, and does not assume disjointness of the fields.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line.Plane
open Fintype
open scoped Classical

variable {G C k : Type*} [Group G] [CommGroup C] [Field k]
    (P : Plane G k) (η : G →* C)

/-- On the determinant-one fibre positive width means both diagonal
characters are one. -/
theorem positive (det : P.Determinant η) (g : G) (hg : η g = 1) :
    (∃ v : k × k, v ≠ 0 ∧ P.act g v = v) ↔ P.Diagonal η g := by
  constructor
  · rintro ⟨v,nz,e⟩
    have d := det g hg
    have sm : P.m g * v.2 = v.2 := congrArg Prod.snd e
    have ml : P.m g = 1 := by
      by_cases z : v.2 = 0
      · have a : P.l g * v.1 = v.1 := by
          simpa only [act,z,mul_zero,add_zero] using congrArg Prod.fst e
        have l : P.l g = 1 := mul_right_cancel₀ (show v.1 ≠ 0 from
          fun h => nz (Prod.ext h z)) (a.trans (one_mul _).symm)
        rwa [l,one_mul] at d
      · exact mul_right_cancel₀ z (sm.trans (one_mul _).symm)
    exact ⟨by rwa [ml,mul_one] at d,ml,hg⟩
  · intro d
    exact ⟨(1,0),by simp,by simp [act,d.1]⟩

theorem fixed_line {g : G} (h : P.Width η g) (v : k × k) : P.act g v = v ↔ v.2 = 0 := by
  rcases v with ⟨x,y⟩
  simp only [act,h.1.1,h.1.2.1,one_mul,Prod.mk.injEq,and_true,add_eq_left,
    mul_eq_zero,or_iff_right h.2]

theorem shear (ns : P.Nonsplit) (distinct : ∃ c, P.l c ≠ P.m c)
    (prime : PrimeField k) (a : k) : ∃ g, P.Diagonal η g ∧ P.b g = a := by
  obtain ⟨u,hu⟩ := P.width_exists η ns distinct
  obtain ⟨n,hn⟩ := prime (a/P.b u)
  exact ⟨u^n,P.diagonal_pow η hu.1 n,by rw [P.b_pow η hu.1,hn,div_mul_cancel₀ _ hu.2]⟩

def widths (ns : P.Nonsplit) (distinct : ∃ c, P.l c ≠ P.m c) (prime : PrimeField k) :
    {a : k // a ≠ 0} × {g : G // P.Kernel η g} ≃ P.Samples η := by
  choose s d b using P.shear η ns distinct prime
  let f : {a : k // a ≠ 0} × {g : G // P.Kernel η g} → P.Samples η :=
    fun z => ⟨z.2.val * s z.1.val, (P.width_shift η z.2.property _).mpr
      ⟨d _,by rw [b]; exact z.1.property⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,u⟩ ⟨c,v⟩ h
    have e : u.val * s a.val = v.val * s c.val := congrArg Subtype.val h
    have t := congrArg P.b e
    rw [P.mul,P.mul,u.property.1.1,v.property.1.1,u.property.2,v.property.2,b,b,
      zero_mul,zero_mul,add_zero,add_zero,one_mul,one_mul] at t
    have eq : a = c := Subtype.ext t
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_right_cancel e))
  · intro g
    let a : {a : k // a ≠ 0} := ⟨P.b g.val,g.property.2⟩
    have h := g.property.1
    have diff := P.diagonal_diff η (h.1.trans (d a.val).1.symm)
      (h.2.1.trans (d a.val).2.1.symm) (h.2.2.trans (d a.val).2.2.symm)
    have e := P.b_diff η diff
    rw [b,(d a.val).2.1,mul_one] at e
    have z : P.b (g.val*(s a.val)⁻¹) = 0 :=
      add_left_cancel (e.symm.trans (add_zero _).symm)
    exact ⟨(a,⟨_,diff,z⟩),Subtype.ext (inv_mul_cancel_right _ _)⟩

theorem ratio [Fintype k] [Fintype G] (ns : P.Nonsplit)
    (distinct : ∃ c, P.l c ≠ P.m c) (prime : PrimeField k) :
    card (P.Samples η) = (card k - 1) * card {g : G // P.Kernel η g} := by
  rw [← card_congr (P.widths η ns distinct prime),card_prod,card_subtype_compl (· = 0),
    card_subtype_eq]

end Selmer.Line.Plane

#print axioms Selmer.Line.Plane.positive
#print axioms Selmer.Line.Plane.fixed_line
#print axioms Selmer.Line.Plane.ratio
