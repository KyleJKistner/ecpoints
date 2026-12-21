import Selmer.SectionBar
import Selmer.ExcisionMaps
import Selmer.ExcisionTraceOmission

/-!
# A section of the omission of unramified local terms

On old sites retain both local components. On the extra sites set
the positive component to zero and use the contracting homotopy on
the restriction of the global component as local correction.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.Retain
open Filter Primitive Boundary Bar RawFibre Subcomplex ContinuousFibre

variable {S T E : Type*} [CommRing E] (e : Retain S T)

section Splice
variable (β : S → Type*)

private def splice (a : ∀ t, β (e.i t)) (b : ∀ v ∉ Set.range e.i, β v) :
    ∀ v, β v := by
  classical
  exact fun v => if hv : v ∈ Set.range e.i then cast (congrArg β hv.choose_spec) (a hv.choose)
    else b v hv

private theorem old_site (a : ∀ t, β (e.i t)) (b : ∀ v ∉ Set.range e.i, β v) (t : T) :
    splice e β a b (e.i t) = a t := by
  have h : e.i t ∈ Set.range e.i := ⟨t,rfl⟩
  rw [splice,dif_pos h]
  have aux (j : T) (hj : e.i j = e.i t) : cast (congrArg β hj) (a j) = a t := by
    have hj' := e.i.injective hj
    subst j
    rfl
  exact aux h.choose h.choose_spec

private theorem extra_site (a : ∀ t, β (e.i t)) (b : ∀ v ∉ Set.range e.i, β v)
    {v : S} (h : v ∉ Set.range e.i) : splice e β a b v = b v h :=
  dif_neg h

variable [∀ v, AddCommGroup (β v)] [∀ v, Module E (β v)]

private theorem splice_add (a c : ∀ t, β (e.i t)) (b d : ∀ v ∉ Set.range e.i, β v) :
    splice e β (a+c) (fun v h => b v h + d v h) = splice e β a b + splice e β c d := by
  funext v
  by_cases h : v ∈ Set.range e.i
  · obtain ⟨t,rfl⟩ := h
    rw [Pi.add_apply,old_site,old_site,old_site,Pi.add_apply]
  · rw [Pi.add_apply,extra_site _ _ _ _ h,extra_site _ _ _ _ h,extra_site _ _ _ _ h]

private theorem splice_smul (r : E) (a : ∀ t, β (e.i t)) (b : ∀ v ∉ Set.range e.i, β v) :
    splice e β (r • a) (fun v h => r • b v h) = r • splice e β a b := by
  funext v
  by_cases h : v ∈ Set.range e.i
  · obtain ⟨t,rfl⟩ := h
    rw [Pi.smul_apply,old_site,old_site,Pi.smul_apply]
  · rw [Pi.smul_apply,extra_site _ _ _ _ h,extra_site _ _ _ _ h]

private def extend : (∀ t, β (e.i t)) →ₗ[E] (∀ v, β v) where
  toFun a := splice e β a (fun _ _ => 0)
  map_add' a c := by simpa using splice_add e β a c (fun _ _ => 0) (fun _ _ => 0)
  map_smul' r a := by simpa using splice_smul e β r a (fun _ _ => 0)

private theorem extend_old (a : ∀ t, β (e.i t)) (t : T) :
    extend e β (E := E) a (e.i t) = a t := old_site e β a (fun _ _ => 0) t

private theorem extend_extra (a : ∀ t, β (e.i t)) {v : S} (h : v ∉ Set.range e.i) :
    extend e β (E := E) a v = 0 := extra_site e β a (fun _ _ => 0) h

end Splice

variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module E V]
  {A : Sites Γ S} {L : Γ →* Module.End E V} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)} (F : Diagram A L N O)
  (K : Diagram (e.old A) L N (e.filters A O))

structure Silent : Prop where
  pos : ∀ t, F.pos (e.i t) = K.pos t
  central : ∀ v ∉ Set.range e.i, ∀ g, A.fr v * g = g * A.fr v
  invert : ∀ v ∉ Set.range e.i,
    Function.Bijective ((L (A.loc v (A.fr v)) - LinearMap.id) : Module.End E V)
  mem : ∀ v ∉ Set.range e.i, ∀ U ∈ O v (A.fr v), A.fr v ∈ U

namespace Silent
variable {e F K} (C : e.Silent F K)

theorem local_silent (v : S) (h : v ∉ Set.range e.i) (C : e.Silent F K) :
    SilentElement (L.comp (A.loc v)) (A.fr v) :=
  ⟨C.central v h,C.invert v h⟩

def rawZero (e : Retain S T) : V × (T → V) →ₗ[E] V × (S → V) where
  toFun w := (w.1,extend e (fun _ => V) (E := E) w.2)
  map_add' _ _ := Prod.ext rfl (map_add _ _ _)
  map_smul' _ _ := Prod.ext rfl (map_smul _ _ _)

def rawOne : One (e.old A) V →ₗ[E] One A V where
  toFun x := (x.1,extend e (fun v => A.D v → V) (E := E) x.2.1,
    splice e (fun _ => V) x.2.2 fun v h => (C.local_silent v h).one (x.1 ∘ A.loc v))
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext (map_add _ _ _) ?_)
    exact Eq.trans (congrArg (splice e (fun _ => V) (x.2.2 + y.2.2))
      (funext fun v => funext fun h =>
        map_add (C.local_silent v h).one (x.1 ∘ A.loc v) (y.1 ∘ A.loc v)))
      (splice_add _ _ _ _ _ _)
  map_smul' r x := by
    refine Prod.ext rfl (Prod.ext (map_smul _ _ _) ?_)
    exact Eq.trans (congrArg (splice e (fun _ => V) (r • x.2.2))
      (funext fun v => funext fun h => map_smul (C.local_silent v h).one r (x.1 ∘ A.loc v)))
      (splice_smul _ _ _ _ _)


def rawTwo : Two (e.old A) V →ₗ[E] Two A V where
  toFun x := (x.1,extend e (fun v => A.D v → A.D v → V) (E := E) x.2.1,
    splice e (fun v => A.D v → V) x.2.2 fun v h => (C.local_silent v h).two (fun g h => x.1 (A.loc v g) (A.loc v h)))
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext (map_add _ _ _) ?_)
    exact Eq.trans (congrArg (splice e (fun v => A.D v → V) (x.2.2 + y.2.2))
      (funext fun v => funext fun h =>
        map_add (C.local_silent v h).two (fun g h => x.1 (A.loc v g) (A.loc v h)) (fun g h => y.1 (A.loc v g) (A.loc v h))))
      (splice_add _ _ _ _ _ _)
  map_smul' r x := by
    refine Prod.ext rfl (Prod.ext (map_smul _ _ _) ?_)
    exact Eq.trans (congrArg (splice e (fun v => A.D v → V) (r • x.2.2))
      (funext fun v => funext fun h => map_smul (C.local_silent v h).two r (fun g h => x.1 (A.loc v g) (A.loc v h))))
      (splice_smul _ _ _ _ _)


def rawThree : Three (e.old A) V →ₗ[E] Three A V where
  toFun x := (x.1,extend e (fun v => A.D v → A.D v → A.D v → V) (E := E) x.2.1,
    splice e (fun v => A.D v → A.D v → V) x.2.2 fun v h => (C.local_silent v h).three (fun g h i => x.1 (A.loc v g) (A.loc v h) (A.loc v i)))
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext (map_add _ _ _) ?_)
    exact Eq.trans (congrArg (splice e (fun v => A.D v → A.D v → V) (x.2.2 + y.2.2))
      (funext fun v => funext fun h =>
        map_add (C.local_silent v h).three (fun g h i => x.1 (A.loc v g) (A.loc v h) (A.loc v i)) (fun g h i => y.1 (A.loc v g) (A.loc v h) (A.loc v i))))
      (splice_add _ _ _ _ _ _)
  map_smul' r x := by
    refine Prod.ext rfl (Prod.ext (map_smul _ _ _) ?_)
    exact Eq.trans (congrArg (splice e (fun v => A.D v → A.D v → V) (r • x.2.2))
      (funext fun v => funext fun h => map_smul (C.local_silent v h).three r (fun g h i => x.1 (A.loc v g) (A.loc v h) (A.loc v i))))
      (splice_smul _ _ _ _ _)


include C in
theorem raw_bottom (w : V × (T → V)) :
    BarSymmetry.bottom A L (rawZero (E := E) e w).1 (rawZero (E := E) e w).2 =
      C.rawOne (BarSymmetry.bottom (e.old A) L w.1 w.2) := by
  refine Prod.ext rfl (Prod.ext (funext fun v => ?_) (funext fun v => ?_))
  · by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      simp only [BarSymmetry.bottom,rawZero,rawOne,LinearMap.coe_mk,AddHom.coe_mk,extend_old]
      rfl
    · simp only [BarSymmetry.bottom,rawZero,rawOne,LinearMap.coe_mk,AddHom.coe_mk,
        extend,extra_site _ _ _ _ h]
      funext g
      simp [d0]
  · by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      simp only [BarSymmetry.bottom,rawZero,rawOne,LinearMap.coe_mk,AddHom.coe_mk,
        old_site,extend_old]
    · simp only [BarSymmetry.bottom,rawZero,rawOne,LinearMap.coe_mk,AddHom.coe_mk,
        extend,extra_site _ _ _ _ h,sub_zero]
      exact ((C.local_silent v h).low w.1).symm

theorem raw_diff (x : One (e.old A) V) :
    diff A L (C.rawOne x) = C.rawTwo (diff (e.old A) L x) := by
  refine Prod.ext rfl (Prod.ext (funext fun v => ?_) (funext fun v => ?_))
  · by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      simp only [diff,rawOne,rawTwo,LinearMap.coe_mk,AddHom.coe_mk,extend_old]
      rfl
    · simp only [diff,rawOne,rawTwo,LinearMap.coe_mk,AddHom.coe_mk,extend,extra_site _ _ _ _ h]
      funext g l
      simp [d1]
  · by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      simp only [diff,rawOne,rawTwo,LinearMap.coe_mk,AddHom.coe_mk,extend_old,old_site]
      rfl
    · have eq : (fun g l => d1 L x.1 (A.loc v g) (A.loc v l)) =
          d1 (L.comp (A.loc v)) (x.1 ∘ A.loc v) := by
        funext g l
        simp [d1]
      simp only [diff,rawOne,rawTwo,LinearMap.coe_mk,AddHom.coe_mk,
        extend,extra_site _ _ _ _ h,Pi.zero_apply,sub_zero,eq,
        (C.local_silent v h).mid]
      rfl

theorem raw_upper (z : Two (e.old A) V) :
    upper A L (C.rawTwo z) = C.rawThree (upper (e.old A) L z) := by
  refine Prod.ext rfl (Prod.ext (funext fun v => ?_) (funext fun v => ?_))
  · by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      simp only [upper,rawTwo,rawThree,LinearMap.coe_mk,AddHom.coe_mk,extend_old]
      rfl
    · simp only [upper,rawTwo,rawThree,LinearMap.coe_mk,AddHom.coe_mk,extend,extra_site _ _ _ _ h]
      funext g l i
      simp [d2]
  · by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      simp only [upper,rawTwo,rawThree,LinearMap.coe_mk,AddHom.coe_mk,extend_old,old_site]
      rfl
    · have eq : (fun g l i => d2 L z.1 (A.loc v g) (A.loc v l) (A.loc v i)) =
          d2 (L.comp (A.loc v)) (fun g l => z.1 (A.loc v g) (A.loc v l)) := by
        funext g l i
        simp [d2]
      simp only [upper,rawTwo,rawThree,LinearMap.coe_mk,AddHom.coe_mk,
        extend,extra_site _ _ _ _ h,sub_zero,eq,(C.local_silent v h).high]


include C in
theorem zero_mem (x : K.B) : rawZero (E := E) e x.val ∈ F.B := by
  refine (F.mem_B _).mpr ?_
  intro v
  change extend e (fun _ => V) (E := E) x.val.2 v ∈ _
  by_cases h : v ∈ Set.range e.i
  · obtain ⟨t,rfl⟩ := h
    rw [extend_old,C.pos]
    exact (K.mem_B _).mp x.property t
  · rw [extend_extra _ _ _ h]
    exact Submodule.zero_mem _

theorem one_mem (x : K.X) : C.rawOne x.val ∈ F.X := by
  obtain ⟨hc,hu⟩ := (K.mem_X _).mp x.property
  refine (F.mem_X _).mpr ⟨hc,?_⟩
  intro v
  change extend e (fun v => A.D v → V) (E := E) x.val.2.1 v ∈ _
  by_cases h : v ∈ Set.range e.i
  · obtain ⟨t,rfl⟩ := h
    rw [extend_old,C.pos]
    exact hu t
  · rw [extend_extra _ _ _ h]
    exact Submodule.zero_mem _

theorem two_mem (z : K.Y) : C.rawTwo z.val ∈ F.Y := by
  obtain ⟨hc,hu,hl⟩ := (K.mem_Y _).mp z.property
  refine (F.mem_Y _).mpr ⟨hc,?_,?_⟩
  · intro v
    change extend e (fun v => A.D v → A.D v → V) (E := E) z.val.2.1 v ∈ _
    by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      rw [extend_old,C.pos]
      exact hu t
    · rw [extend_extra _ _ _ h]
      exact Submodule.zero_mem _
  · intro v
    simp only [rawTwo,LinearMap.coe_mk,AddHom.coe_mk]
    by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      rw [old_site]
      exact hl t
    · rw [extra_site _ _ _ _ h]
      exact (C.local_silent v h).continuous_two (C.mem v h) (F.res2 hc v)

theorem three_mem (z : K.Z) : C.rawThree z.val ∈ F.Z := by
  obtain ⟨hc,hu,hl⟩ := (K.mem_Z _).mp z.property
  refine (F.mem_Z _).mpr ⟨hc,?_,?_⟩
  · intro v
    change extend e (fun v => A.D v → A.D v → A.D v → V) (E := E) z.val.2.1 v ∈ _
    by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      rw [extend_old,C.pos]
      exact hu t
    · rw [extend_extra _ _ _ h]
      exact Submodule.zero_mem _
  · intro v
    simp only [rawThree,LinearMap.coe_mk,AddHom.coe_mk]
    by_cases h : v ∈ Set.range e.i
    · obtain ⟨t,rfl⟩ := h
      rw [old_site]
      exact hl t
    · rw [extra_site _ _ _ _ h]
      apply (C.local_silent v h).continuous_three (C.mem v h)
      intro g l i
      obtain ⟨U,hU,P,hP,Q,hQ,he⟩ := hc (A.loc v g) (A.loc v l) (A.loc v i)
      exact ⟨A.loc v ⁻¹' U,F.loc v g hU,A.loc v ⁻¹' P,F.loc v l hP,
        A.loc v ⁻¹' Q,F.loc v i hQ,fun _ ha _ hb _ hd => he _ ha _ hb _ hd⟩


def zero : K.B →ₗ[E] F.B :=
  ((rawZero (E := E) e).comp K.B.subtype).codRestrict F.B C.zero_mem

def one : K.X →ₗ[E] F.X :=
  (C.rawOne.comp K.X.subtype).codRestrict F.X C.one_mem

def two : K.Y →ₗ[E] F.Y :=
  (C.rawTwo.comp K.Y.subtype).codRestrict F.Y C.two_mem

def three : K.Z →ₗ[E] F.Z :=
  (C.rawThree.comp K.Z.subtype).codRestrict F.Z C.three_mem

theorem comm_zero (u : K.B) : F.differential₀ (C.zero u) = C.one (K.differential₀ u) :=
  Subtype.ext (C.raw_bottom u.val)

theorem comm (x : K.X) : F.differential₁ (C.one x) = C.two (K.differential₁ x) :=
  Subtype.ext (C.raw_diff x.val)

theorem comm_two (z : K.Y) : F.differential₂ (C.two z) = C.three (K.differential₂ z) :=
  Subtype.ext (C.raw_upper z.val)

theorem global_one (x : K.X) : (C.one x).val.1 = x.val.1 := rfl

theorem global_two (z : K.Y) : (C.two z).val.1 = z.val.1 := rfl

theorem cycles (z : K.Y) (hz : upper (e.old A) L z.val = 0) :
    upper A L (C.two z).val = 0 := by
  rw [← F.criterion,C.comm_two,(K.criterion z).mpr hz,map_zero]

include C in
theorem fits : (e.drop A).Fits F K where
  continuous := e.continuous A N O
  action _ := rfl
  first t _ h := by
    change _ ∈ (F.pos (e.i t)).u1 at h
    rw [C.pos] at h
    exact h
  second t _ h := by
    change _ ∈ (F.pos (e.i t)).u2 at h
    rw [C.pos] at h
    exact h

include C in
theorem bottom : (e.drop A).FitsBottom F K := by
  intro t
  change (F.pos (e.i t)).u0 ≤ _
  rw [C.pos]

include C in
theorem high : (e.drop A).FitsUpper F K := by
  intro t _ h
  change _ ∈ (F.pos (e.i t)).u3 at h
  rw [C.pos] at h
  exact h


theorem drop_zero (u : K.B) : Arrow.Fits.zero C.bottom (C.zero u) = u := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun t => ?_)
  exact extend_old e (fun _ => V) (E := E) u.val.2 t

theorem drop_one (x : K.X) : C.fits.one (C.one x) = x := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
  · exact extend_old e (fun v => A.D v → V) (E := E) x.val.2.1 t
  · exact old_site e (fun _ => V) x.val.2.2
      (fun v h => (C.local_silent v h).one (x.val.1 ∘ A.loc v)) t

theorem drop_two (z : K.Y) : C.fits.two (C.two z) = z := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
  · exact extend_old e (fun v => A.D v → A.D v → V) (E := E) z.val.2.1 t
  · exact old_site e (fun v => A.D v → V) z.val.2.2
      (fun v h => (C.local_silent v h).two fun g l => z.val.1 (A.loc v g) (A.loc v l)) t

theorem drop_three (z : K.Z) : C.fits.three C.high (C.three z) = z := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext (funext fun t => ?_) (funext fun t => ?_))
  · exact extend_old e (fun v => A.D v → A.D v → A.D v → V) (E := E) z.val.2.1 t
  · exact old_site e (fun v => A.D v → A.D v → V) z.val.2.2
      (fun v h => (C.local_silent v h).three fun g l i =>
        z.val.1 (A.loc v g) (A.loc v l) (A.loc v i)) t

variable [StarRing E] (f : Translation.Form E V)

theorem left_comm (z : K.Y) (x : K.X) :
    (e.drop A).top E (left A f L (C.two z).val (C.one x).val) = left (e.old A) f L z.val x.val := by
  rw [← C.fits.left_comm,C.drop_two,C.drop_one]

theorem right_comm (x : K.X) (z : K.Y) :
    (e.drop A).top E (right A f L (C.one x).val (C.two z).val) = right (e.old A) f L x.val z.val := by
  rw [← C.fits.right_comm,C.drop_one,C.drop_two]

#print axioms comm_zero
#print axioms comm
#print axioms comm_two
#print axioms cycles
#print axioms drop_zero
#print axioms drop_one
#print axioms drop_two
#print axioms drop_three
#print axioms left_comm
#print axioms right_comm

end Silent
end Selmer.ExcisionTrace.Retain

