import Selmer.ExcisionMapsProduct

/-!
# The product in order (1,2) and strict isometry on cycles

The outgoing differential of each compact product is the same
degree-four cup applied to the two degree-two factors in the
appropriate order. Thus a scalar trace homotopy gives a single
skew-Hermitian homotopy for the two projected products on the
complex truncated to degree-two cycles.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace
open Filter Primitive Boundary Bar RawFibre Subcomplex ContinuousFibre
open ScalarRealization ScalarRealization.Compact

variable {Γ S E V : Type*} [Group Γ] [CommRing E] [StarRing E]
  [AddCommGroup V] [Module E V] {A : Sites Γ S}
  (f : Translation.Form E V) (L : Γ →* Module.End E V) (ξ : Γ →* E)
  (sim : ∀ g a b, f.pair (L g a) (L g b) = ξ g * f.pair a b)

include sim in
theorem global_right (x : Γ → V) (z : Γ → Γ → V) (hz : d2 L z = 0) (g h i j : Γ) :
    d₃ ξ (cup12 f L x z) g h i j = f.pair (d1 L x g h) (L (g*h) (z i j)) := by
  have e : d₃ ξ (cup12 f L x z) g h i j =
      f.pair (d1 L x g h) (L (g*h) (z i j)) -
      f.pair (x g) (L g (d2 L z h i j)) := by
    simp only [d₃,LinearMap.coe_mk,AddHom.coe_mk,cup12,d2,d1,map_mul,
      Module.End.mul_apply,map_add,map_sub,f.add,sub_left,Bar.add_right,sub_right,sim]
    abel
  simp only [e,hz,Pi.zero_apply,map_zero,f.zero_right,sub_zero]

include sim in
theorem leibniz02 (w : V) (c : Γ → Γ → V) (hc : d2 L c = 0) :
    d₂ ξ (cup02 f L w c) = cup12 f L (d0 L w) c := by
  funext g h i
  have e : d₂ ξ (cup02 f L w c) g h i =
      cup12 f L (d0 L w) c g h i + f.pair w (d2 L c g h i) := by
    simp only [d₂,cup02,cup12,d0,d2,sub_left,Bar.add_right,sub_right,sim]
    abel
  simp only [e,hc,Pi.zero_apply,f.zero_right,add_zero]


include sim in
theorem local_right (z u : Γ → Γ → V) (h x b : Γ → V) (w : V)
    (dz : d2 L z = 0) (dh : d1 L h = z - u)
    (iso : ∀ g j i, f.pair (b g) (L g (u j i)) = 0) (g i j : Γ) :
    cup12 f L x z g i j - d₂ ξ (cup02 f L w z - cup11 f L b h) g i j =
      cup12 f L (x - b - d0 L w) z g i j + cup21 f L (d1 L b) h g i j := by
  have d : d₂ ξ (cup02 f L w z - cup11 f L b h) =
      d₂ ξ (cup02 f L w z) - s2 ξ (cup11 f L b h) := by
    funext a b c; simp only [d₂,s2,Pi.sub_apply,mul_sub]; abel
  rw [d,leibniz02 f L ξ sim w z dz,leibniz11 f L ξ sim,dh]
  simp only [Pi.sub_apply,cup12,map_sub,sub_right,sub_left,iso]
  abel

variable {L f ξ} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  (F : Diagram A L N O) (good : ∀ v, (F.pos v).Good f (ξ.comp (A.loc v)))

theorem continuous_right (f : Translation.Form E V) (x : F.X) (z : F.Y) :
    right A f L x.val z.val ∈ C A E N O := by
  obtain ⟨hc,_,hl⟩ := (F.mem_Y _).mp z.property
  obtain ⟨hx,hb⟩ := (F.mem_X _).mp x.property
  constructor
  · intro g h i
    obtain ⟨U,hU,V,hV,eq⟩ := hc h i
    refine ⟨_,(hx g).and (F.act g),U,hU,V,hV,?_⟩
    intro g' hg h' hh i' hi
    change x.val.1 g' = x.val.1 g ∧ L g' = L g at hg
    simp only [right,cup12,hg.1,hg.2,eq h' hh i' hi]
  intro v
  apply (c2 E E (O v)).sub_mem
  · intro g h
    obtain ⟨U,hU,V,hV,eq⟩ := F.res2 hc v g h
    refine ⟨U,hU,V,hV,?_⟩
    intro g' hg h' hh
    exact congrArg (f.pair (x.val.2.2 v)) (eq g' hg h' hh)
  · intro g h
    refine ⟨_,((F.pos v).lc1 _ (hb v) g).and (F.action v g),_,hl v h,?_⟩
    intro g' hg h' hh
    change x.val.2.1 v g' = x.val.2.1 v g ∧
      (L.comp (A.loc v)) g' = (L.comp (A.loc v)) g at hg
    change z.val.2.2 v h' = z.val.2.2 v h at hh
    rw [cup11,hg.1,hg.2,hh,cup11]


include sim good in
theorem outgoing_right (x : F.X) (z : F.Y) (hz : upper A L z.val = 0) :
    outgoing A ξ (right A f L x.val z.val) = correction A f L (F.differential₁ x).val z.val := by
  have dz := Subcomplex.closed A L hz
  funext t
  rcases t with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩
  · exact global_right f L ξ sim _ _ dz.1 g h i j
  let vL := L.comp (A.loc v)
  let c := A.restrict₂ z.val.1 v
  have dc : d2 vL c = 0 := by
    funext a b d
    simpa only [vL,c,d2,Sites.restrict₂,MonoidHom.comp_apply,map_mul,Pi.zero_apply]
      using congrFun (congrFun (congrFun dz.1 (A.loc v a)) (A.loc v b)) (A.loc v d)
  have iso (g j i : A.D v) :
      f.pair (x.val.2.1 v g) (vL g (z.val.2.1 v j i)) = 0 := by
    rcases (F.admissible _ _ good).sites v with ⟨U,stable,zero,_,hX,hY⟩ | ⟨hzero,_⟩
    · exact zero _ (hX x g) _ (stable g _ (hY z j i))
    · rw [hzero z,Pi.zero_apply,Pi.zero_apply,map_zero,f.zero_right]
  have e := local_right f vL (ξ.comp (A.loc v)) (fun a => sim (A.loc v a))
    _ _ _ (x.val.1 ∘ A.loc v) _ (x.val.2.2 v) dc (dz.2 v) iso g h i
  simpa only [outgoing,Sum.elim_inr,LinearMap.coe_mk,AddHom.coe_mk,right,correction,Diagram.differential₁,
    restrict_val,diff,Sites.restrict₂,MonoidHom.comp_apply,Function.comp_apply,Pi.sub_apply,
    cup21,cup12,d1,vL,c] using e

include sim good in
theorem closed_right (x : F.X) (hx : F.differential₁ x = 0) (z : F.Y)
    (hz : upper A L z.val = 0) : right A f L x.val z.val ∈ Z A ξ N O := by
  apply (closed_iff _ _).mpr
  refine ⟨continuous_right F f x z,?_⟩
  rw [outgoing_right sim F good x z hz,hx]
  funext i
  rcases i with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩ <;>
    simp [correction,cup12,cup21,Sites.restrict₂]


section Correction
variable (A f L)

theorem correction_add_left (a b z : Two A V) :
    correction A f L (a+b) z = correction A f L a z + correction A f L b z := by
  funext x
  rcases x with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩ <;>
    simp [correction,cup12,cup21,Sites.restrict₂,f.add,add_add_add_comm]

theorem correction_smul_left (a z : Two A V) (r : E) :
    correction A f L (r • a) z = r • correction A f L a z := by
  funext x
  rcases x with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩ <;>
    simp [correction,cup12,cup21,Sites.restrict₂,f.smul,mul_add]

/-- The degree-four compact product followed by the trace homotopy
and the same skew projection as on the two-term models. -/
def skewHomotopy (a : E) (ha : star a = a) (H : (Index4 A → E) →ₗ[E] E) :
    Translation.Form E (Two A V) where
  pair z w := a * (H (correction A f L z w) - star (H (correction A f L w z)))
  add x y z := by
    rw [correction_add_left,correction_add,map_add,map_add,star_add,add_sub_add_comm,mul_add]
  smul r x z := by
    rw [correction_smul_left,correction_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      StarMul.star_mul,star_star,mul_comm _ r,← mul_sub,mul_left_comm]
  skew x y := by rw [StarMul.star_mul,ha,star_sub,star_star,← neg_mul,neg_sub,mul_comm]

end Correction

namespace Arrow.Fits
variable {G T : Type*} [Group G] {B : Sites G T} {L' : G →* Module.End E V}
  {M : G → Filter G} {P : ∀ v, B.D v → Filter (B.D v)}
  {e : Arrow A B} {F} {K : Diagram B L' M P} (D : e.Fits F K)
  {k : Type*} [Field k] [Algebra k E] [FiniteDimensional k E]
  {χ : Γ →* k} [Fintype T]
  (sim₀ : ∀ g a b, f.pair (L g a) (L g b) = twist E χ g * f.pair a b)
  (pos : ∀ v, (F.pos v).Good f ((twist E χ).comp (A.loc v)))
  (van : Vanishing χ N)
  {J U : Type*} [Group J] [Fintype U] {B' : Sites J U}
  {M' : J → Filter J} {P' : ∀ v, B'.D v → Filter (B'.D v)}
  {L'' : J →* Module.End E V} {K' : Diagram B' L'' M' P'}
  {e' : Arrow A B'} (D' : e'.Fits F K')
  (t : ScalarRealization.Data B (χ.comp e.φ) M P)
  (u : ScalarRealization.Data B' (χ.comp e'.φ) M' P')

include sim₀ pos van in
theorem compare_both (agree : e.EqualSum (O := O) e' t u)
    (x : F.X) (z : F.Y) (hx : F.differential₁ x = 0)
    (hz : upper A L z.val = 0) :
    t.trace E (left B f L' (D.two z).val (D.one x).val) =
      u.trace E (left B' f L'' (D'.two z).val (D'.one x).val) ∧
    t.trace E (right B f L' (D.one x).val (D.two z).val) =
      u.trace E (right B' f L'' (D'.one x).val (D'.two z).val) := by
  rw [D.left_comm,D'.left_comm,D.right_comm,D'.right_comm]
  exact ⟨e.compare D.continuous E e' D'.continuous t u van F.loc agree _
      (closed_left sim₀ F pos z hz x hx),
    e.compare D.continuous E e' D'.continuous t u van F.loc agree _
      (closed_right sim₀ F pos x hx z hz)⟩

include sim₀ pos van in
theorem compare_skew (agree : e.EqualSum (O := O) e' t u)
    (a : E) (x : F.X) (z : F.Y) (hx : F.differential₁ x = 0)
    (hz : upper A L z.val = 0) :
    a * (t.trace E (left B f L' (D.two z).val (D.one x).val) -
      star (t.trace E (right B f L' (D.one x).val (D.two z).val))) =
    a * (u.trace E (left B' f L'' (D'.two z).val (D'.one x).val) -
      star (u.trace E (right B' f L'' (D'.one x).val (D'.two z).val))) := by
  obtain ⟨hl,hr⟩ := D.compare_both sim₀ pos van D' t u agree x z hx hz
  rw [hl,hr]

include sim₀ pos van in
/-- The projected products agree up to one skew-Hermitian homotopy on the
source truncated to degree-two cycles. In particular, no integral
closedness assumption is made on the degree-one representatives. -/
theorem compare_skew_homotopy (agree : e.EqualSum (O := O) e' t u)
    {a : E} (half : a + a = 1) :
    ∃ J : Translation.Form E (Two A V), ∀ (x : F.X) (z : F.Y), upper A L z.val = 0 →
      a * (t.trace E (left B f L' (D.two z).val (D.one x).val) -
        star (t.trace E (right B f L' (D.one x).val (D.two z).val))) -
      a * (u.trace E (left B' f L'' (D'.two z).val (D'.one x).val) -
        star (u.trace E (right B' f L'' (D'.one x).val (D'.two z).val))) =
        J.pair z.val (F.differential₁ x).val ∧
      a * (t.trace E (right B f L' (D.one x).val (D.two z).val) -
        star (t.trace E (left B f L' (D.two z).val (D.one x).val))) -
      a * (u.trace E (right B' f L'' (D'.one x).val (D'.two z).val) -
        star (u.trace E (left B' f L'' (D'.two z).val (D'.one x).val))) =
        J.pair (F.differential₁ x).val z.val := by
  obtain ⟨H,hH⟩ := e.compare_homotopy D.continuous E e' D'.continuous t u van F.loc agree
  refine ⟨skewHomotopy A f L a (Pairing.star_half half) H,?_⟩
  intro x z hz
  have hl := hH _ (continuous_left F f z x)
  have hr := hH _ (continuous_right F f x z)
  rw [outgoing_left sim₀ F pos z hz x] at hl
  rw [outgoing_right sim₀ F pos x z hz] at hr
  rw [D.left_comm,D'.left_comm,D.right_comm,D'.right_comm]
  constructor
  · rw [← mul_sub,sub_sub_sub_comm,← star_sub,hl,hr]
    rfl
  · rw [← mul_sub,sub_sub_sub_comm,← star_sub,hr,hl]
    rfl


include sim₀ pos van in
/-- Agreement of (A.4) modulo any star-stable ideal on lifts of degree-one
cycles and actual degree-two cycles. -/
theorem compare_skew_mod (agree : e.EqualSum (O := O) e' t u)
    {a : E} (half : a + a = 1) {I : Ideal E} (hs : ∀ r ∈ I, star r ∈ I)
    (x : F.X) (z : F.Y) (hx : F.differential₁ x ∈ I • (⊤ : Submodule E F.Y))
    (hz : upper A L z.val = 0) :
    Ideal.Quotient.mk I (a * (t.trace E (left B f L' (D.two z).val (D.one x).val) -
      star (t.trace E (right B f L' (D.one x).val (D.two z).val)))) =
    Ideal.Quotient.mk I (a * (u.trace E (left B' f L'' (D'.two z).val (D'.one x).val) -
      star (u.trace E (right B' f L'' (D'.one x).val (D'.two z).val)))) := by
  obtain ⟨J,hJ⟩ := D.compare_skew_homotopy sim₀ pos van D' t u agree half
  rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem,(hJ x z hz).1]
  refine Submodule.smul_induction_on (p := fun w => J.pair z.val w ∈ I)
    (Reduction.map_filtration F.Y.subtype hx) ?_ ?_
  · intro r hr w _
    rw [J.smul_right]
    exact I.mul_mem_right _ (hs _ hr)
  · intro w y hw hy
    rw [Bar.add_right]
    exact I.add_mem hw hy


end Arrow.Fits
end Selmer.ExcisionTrace

#print axioms Selmer.ExcisionTrace.closed_right
#print axioms Selmer.ExcisionTrace.Arrow.Fits.compare_both
#print axioms Selmer.ExcisionTrace.Arrow.Fits.compare_skew


#print axioms Selmer.ExcisionTrace.outgoing_right
#print axioms Selmer.ExcisionTrace.Arrow.Fits.compare_skew_homotopy
#print axioms Selmer.ExcisionTrace.Arrow.Fits.compare_skew_mod
