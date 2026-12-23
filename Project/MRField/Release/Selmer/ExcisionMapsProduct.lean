import MRField.Release.Selmer.ExcisionMaps
import MRField.Release.Selmer.ExcisionTrace

/-!
# The outgoing differential of the compact fibre product

For closed z, the outgoing differential of z cup x factors through
the differential of x. This controls products modulo a star-stable ideal.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace
open Filter Primitive Boundary Bar RawFibre Subcomplex ContinuousFibre
open ScalarRealization ScalarRealization.Compact

variable {Γ S E V : Type*} [Group Γ] [CommRing E] [StarRing E]
  [AddCommGroup V] [Module E V] (A : Sites Γ S)
  (f : Translation.Form E V) (L : Γ →* Module.End E V) (ξ : Γ →* E)
  (sim : ∀ g a b, f.pair (L g a) (L g b) = ξ g * f.pair a b)

include sim in
theorem global_left (z : Γ → Γ → V) (x : Γ → V) (hz : d2 L z = 0)
    (g h i j : Γ) :
    d₃ ξ (cup21 f L z x) g h i j = f.pair (z g h) (L (g*h) (d1 L x i j)) := by
  have e : d₃ ξ (cup21 f L z x) g h i j =
      f.pair (d2 L z g h i) (L (g*h*i) (x j)) +
      f.pair (z g h) (L (g*h) (d1 L x i j)) := by
    simp only [d₃, LinearMap.coe_mk, AddHom.coe_mk, cup21, d2, d1, map_mul,
      Module.End.mul_apply, map_add, map_sub, f.add, sub_left, Bar.add_right, sub_right, sim]
    abel
  rw [e,hz,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,f.zero_left,zero_add]


include sim in
theorem local_left (z u : Γ → Γ → V) (h x b : Γ → V) (w : V)
    (du : d2 L u = 0) (dh : d1 L h = z - u)
    (iso : ∀ g j i, f.pair (u g j) (L (g*j) (b i)) = 0) (g j i : Γ) :
    cup21 f L z x g j i - d₂ ξ (cup11 f L h x + cup20 f L u w) g j i =
      cup12 f L h (d1 L x) g j i + cup21 f L u (x - b - d0 L w) g j i := by
  have d : d₂ ξ (cup11 f L h x + cup20 f L u w) =
      s2 ξ (cup11 f L h x) + s2 ξ (cup20 f L u w) := by
    funext a b c; simp only [d₂,s2,Pi.add_apply,mul_add]; abel
  rw [d,leibniz11 f L ξ sim,← BarSymmetry.leibniz20 f L ξ sim _ _ du,dh]
  simp only [Pi.add_apply,Pi.sub_apply,cup21,map_sub,sub_right,sub_left,iso]
  abel

def correction (z t : Two A V) : Index4 A → E
  | .inl (g,h,i,j) => f.pair (z.1 g h) (L (g*h) (t.1 i j))
  | .inr ⟨v,g,h,i⟩ =>
    cup12 f (L.comp (A.loc v)) (z.2.2 v) (A.restrict₂ t.1 v) g h i +
    cup21 f (L.comp (A.loc v)) (z.2.1 v) (t.2.2 v) g h i


theorem correction_add (z a b : Two A V) :
    correction A f L z (a+b) = correction A f L z a + correction A f L z b := by
  funext x
  rcases x with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩ <;>
    simp [correction,cup12,cup21,Sites.restrict₂,Bar.add_right,add_add_add_comm]

theorem correction_smul (z a : Two A V) (r : E) :
    correction A f L z (r • a) = star r • correction A f L z a := by
  funext x
  rcases x with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩ <;>
    simp [correction,cup12,cup21,Sites.restrict₂,f.smul_right,mul_add]

theorem correction_mem (z : Two A V) {I : Ideal E} (hs : ∀ r ∈ I, star r ∈ I)
    {a : Two A V} (ha : a ∈ I • (⊤ : Submodule E (Two A V))) :
    correction A f L z a ∈ I • (⊤ : Submodule E (Index4 A → E)) := by
  refine Submodule.smul_induction_on
    (p := fun t => correction A f L z t ∈ I • (⊤ : Submodule E (Index4 A → E))) ha ?_ ?_
  · intro r hr t _
    rw [correction_smul]
    exact Submodule.smul_mem_smul (hs r hr) Submodule.mem_top
  · intro a b ha hb
    rw [correction_add]
    exact Submodule.add_mem _ ha hb

variable {A L f ξ} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  (F : Diagram A L N O) (good : ∀ v, (F.pos v).Good f (ξ.comp (A.loc v)))


include good sim in
theorem outgoing_left (z : F.Y) (hz : upper A L z.val = 0) (x : F.X) :
    outgoing A ξ (left A f L z.val x.val) = correction A f L z.val (F.differential₁ x).val := by
  have h := Subcomplex.closed A L hz
  funext t
  rcases t with ⟨g,l,i,j⟩ | ⟨v,g,l,i⟩
  · exact global_left f L ξ sim _ _ h.1 g l i j
  have du : d2 (L.comp (A.loc v)) (z.val.2.1 v) = 0 :=
    congrArg (fun b : Three A V => b.2.1 v) hz
  have iso (g l i : A.D v) :
      f.pair (z.val.2.1 v g l) ((L.comp (A.loc v)) (g*l) (x.val.2.1 v i)) = 0 := by
    rcases (F.admissible _ _ good).sites v with ⟨U,stable,zero,_,hX,hY⟩ | ⟨hzero,_⟩
    · exact zero _ (hY z g l) _ (stable (g*l) _ (hX x i))
    · rw [hzero z]; exact f.zero_left _
  have e := local_left f (L.comp (A.loc v)) (ξ.comp (A.loc v))
    (fun g => sim (A.loc v g)) _ _ _ (x.val.1 ∘ A.loc v) _ (x.val.2.2 v) du (h.2 v) iso g l i
  simpa only [outgoing,Sum.elim_inr,LinearMap.coe_mk,AddHom.coe_mk,left,correction,Diagram.differential₁,
    restrict_val,diff,Sites.restrict₂,MonoidHom.comp_apply,Function.comp_apply,Pi.sub_apply,
    cup21,cup12,d1,map_mul,Module.End.mul_apply] using e


/-- Both components of the compact product are continuous, including
the positive contribution in degree two. -/
theorem continuous_left (f : Translation.Form E V) (z : F.Y) (x : F.X) :
    left A f L z.val x.val ∈ C A E N O := by
  obtain ⟨hc,hp,hl⟩ := (F.mem_Y _).mp z.property
  have hx := ((F.mem_X _).mp x.property).1
  constructor
  · intro g h i
    obtain ⟨U,hU,V,hV,eq⟩ := hc g h
    obtain ⟨P,hP,Q,hQ,mul⟩ := F.mul g h _ (F.act (g*h))
    refine ⟨U ∩ P,inter_mem hU hP,V ∩ Q,inter_mem hV hQ,_,hx i,?_⟩
    intro g' hg h' hh i' hi
    have he : L (g'*h') = L (g*h) := mul g' hg.2 h' hh.2
    change x.val.1 i' = x.val.1 i at hi
    simp only [left,cup21,eq g' hg.1 h' hh.1,he,hi]
  intro v
  apply (c2 E E (O v)).add_mem
  · intro g h
    refine ⟨_,(hl v g).and (F.action v g),_,F.res1 hx v h,?_⟩
    intro g' hg h' hh
    change z.val.2.2 v g' = z.val.2.2 v g ∧
      (L.comp (A.loc v)) g' = (L.comp (A.loc v)) g at hg
    change (x.val.1 ∘ A.loc v) h' = (x.val.1 ∘ A.loc v) h at hh
    rw [cup11,hg.1,hg.2,hh,cup11]
  · intro g h
    obtain ⟨U,hU,V,hV,eq⟩ := (F.pos v).lc2 _ (hp v) g h
    obtain ⟨P,hP,Q,hQ,mul⟩ := F.local_mul v g h _ (F.action v (g*h))
    refine ⟨U ∩ P,inter_mem hU hP,V ∩ Q,inter_mem hV hQ,?_⟩
    intro g' hg h' hh
    have he : (L.comp (A.loc v)) (g'*h') = (L.comp (A.loc v)) (g*h) :=
      mul g' hg.2 h' hh.2
    rw [cup20,eq g' hg.1 h' hh.1,he,cup20]

include good sim in
theorem closed_left (z : F.Y) (hz : upper A L z.val = 0) (x : F.X)
    (hx : F.differential₁ x = 0) : left A f L z.val x.val ∈ Z A ξ N O := by
  apply (closed_iff _ _).mpr
  refine ⟨continuous_left F f z x,?_⟩
  rw [outgoing_left sim F good z hz x,hx]
  funext i
  rcases i with ⟨g,h,i,j⟩ | ⟨v,g,h,i⟩ <;>
    simp [correction,cup12,cup21,Sites.restrict₂]


variable {I : Ideal E}

include good sim in
theorem outgoing_mem (hs : ∀ r ∈ I, star r ∈ I)
    (x : F.X) (z : F.Y) (hx : F.differential₁ x ∈ I • (⊤ : Submodule E F.Y))
    (hz : upper A L z.val = 0) :
    outgoing A ξ (left A f L z.val x.val) ∈ I • (⊤ : Submodule E (Index4 A → E)) := by
  rw [outgoing_left sim F good z hz x]
  exact correction_mem A f L z.val hs (Reduction.map_filtration F.Y.subtype hx)

include good sim in
/-- A compact trace homotopy vanishes on this product modulo I. -/
theorem congr_of_homotopy (hs : ∀ r ∈ I, star r ∈ I) (t u : A.Top E →ₗ[E] E)
    (hom : ∃ H : (Index4 A → E) →ₗ[E] E, ∀ z ∈ C A E N O,
      t z - u z = H (outgoing A ξ z))
    (x : F.X) (z : F.Y) (hx : F.differential₁ x ∈ I • (⊤ : Submodule E F.Y))
    (hz : upper A L z.val = 0) :
    Ideal.Quotient.mk I (t (left A f L z.val x.val)) =
      Ideal.Quotient.mk I (u (left A f L z.val x.val)) := by
  obtain ⟨H,hH⟩ := hom
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hH _ (continuous_left F f z x)]
  have h := Reduction.map_filtration H (outgoing_mem sim F good hs x z hx hz)
  change _ ∈ I * (⊤ : Ideal E) at h
  rwa [Ideal.mul_top] at h

namespace Arrow.Fits
variable {G T : Type*} [Group G] {B : Sites G T} {L' : G →* Module.End E V}
  {M : G → Filter G} {P : ∀ v, B.D v → Filter (B.D v)}
  {e : Arrow A B} {F} {K : Diagram B L' M P} (D : e.Fits F K)

include good sim in
theorem isometry (hs : ∀ r ∈ I, star r ∈ I)
    {t : B.Top E →ₗ[E] E} {u : A.Top E →ₗ[E] E}
    (hom : ∃ H : (Index4 A → E) →ₗ[E] E, ∀ z ∈ C A E N O,
      t (e.top E z) - u z = H (outgoing A ξ z))
    (x : F.X) (z : F.Y) (hx : F.differential₁ x ∈ I • (⊤ : Submodule E F.Y))
    (hz : upper A L z.val = 0) :
    Ideal.Quotient.mk I (t (left B f L' (D.two z).val (D.one x).val)) =
      Ideal.Quotient.mk I (u (left A f L z.val x.val)) := by
  rw [D.left_comm]
  exact congr_of_homotopy sim F good hs (t.comp (e.top E)) u hom x z hx hz


variable {k : Type*} [Field k] [Algebra k E] [FiniteDimensional k E]
  {χ : Γ →* k} [Fintype T]
  (sim₀ : ∀ g a b, f.pair (L g a) (L g b) = twist E χ g * f.pair a b)
  (pos : ∀ v, (F.pos v).Good f ((twist E χ).comp (A.loc v)))
  (van : Vanishing χ N)

include sim₀ pos van in
theorem scalar_isometry [Fintype S] (hs : ∀ r ∈ I, star r ∈ I)
    (u : ScalarRealization.Data A χ N O) (t : ScalarRealization.Data B (χ.comp e.φ) M P)
    (agreement : e.Compatible u t)
    (x : F.X) (z : F.Y) (hx : F.differential₁ x ∈ I • (⊤ : Submodule E F.Y))
    (hz : upper A L z.val = 0) :
    Ideal.Quotient.mk I (t.trace E (left B f L' (D.two z).val (D.one x).val)) =
      Ideal.Quotient.mk I (u.trace E (left A f L z.val x.val)) :=
  D.isometry sim₀ pos hs (e.homotopy D.continuous E u t van F.loc agreement) x z hx hz

variable {J U : Type*} [Group J] [Fintype U] {B' : Sites J U}
  {M' : J → Filter J} {P' : ∀ v, B'.D v → Filter (B'.D v)}
  {L'' : J →* Module.End E V} {K' : Diagram B' L'' M' P'}
  {e' : Arrow A B'} (D' : e'.Fits F K')
  (t : ScalarRealization.Data B (χ.comp e.φ) M P)
  (u : ScalarRealization.Data B' (χ.comp e'.φ) M' P')

include sim₀ pos van in
/-- Compare the two arrows in (A.5) directly, without an intermediate
choice of compact trace. -/
theorem compare_product (hs : ∀ r ∈ I, star r ∈ I)
    (agree : e.EqualSum (O := O) e' t u)
    (x : F.X) (z : F.Y) (hx : F.differential₁ x ∈ I • (⊤ : Submodule E F.Y))
    (hz : upper A L z.val = 0) :
    Ideal.Quotient.mk I (t.trace E (left B f L' (D.two z).val (D.one x).val)) =
      Ideal.Quotient.mk I (u.trace E (left B' f L'' (D'.two z).val (D'.one x).val)) := by
  rw [D.left_comm,D'.left_comm]
  exact congr_of_homotopy sim₀ F pos hs ((t.trace E).comp (e.top E))
    ((u.trace E).comp (e'.top E))
    (e.compare_homotopy D.continuous E e' D'.continuous t u van F.loc agree) x z hx hz

end Arrow.Fits
end Selmer.ExcisionTrace

#print axioms Selmer.ExcisionTrace.outgoing_left
#print axioms Selmer.ExcisionTrace.closed_left
#print axioms Selmer.ExcisionTrace.Arrow.Fits.isometry
#print axioms Selmer.ExcisionTrace.Arrow.Fits.scalar_isometry
#print axioms Selmer.ExcisionTrace.Arrow.Fits.compare_product

