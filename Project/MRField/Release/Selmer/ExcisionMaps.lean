import MRField.Release.Selmer.ExcisionTraceArrow
import MRField.Release.Selmer.ContinuousFibreDiagram
import MRField.Release.Selmer.Excision

/-!
# Pullback of the continuous fibre along the arrows in (A.5)

The maps on functions use global and local restriction with the given
square. On the continuous fibre, the only conditions on positive
summands are preservation under pullback. We prove both untraced
product identities on arbitrary cochains, including the correction
terms in the fibre.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.Arrow
open Filter Primitive Boundary Bar RawFibre Subcomplex ContinuousFibre

variable {Γ G S T E V : Type*} [Group Γ] [Group G] [CommRing E]
  [AddCommGroup V] [Module E V] {A : Sites Γ S} {B : Sites G T}
  (e : Arrow A B)

def rawZero : V × (S → V) →ₗ[E] V × (T → V) where
  toFun x := (x.1,fun v => x.2 (e.j v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawOne : One A V →ₗ[E] One B V where
  toFun x := (fun g => x.1 (e.φ g),
    fun v g => x.2.1 (e.j v) (e.r v g),fun v => x.2.2 (e.j v))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawTwo : Two A V →ₗ[E] Two B V where
  toFun z := (fun g h => z.1 (e.φ g) (e.φ h),
    fun v g h => z.2.1 (e.j v) (e.r v g) (e.r v h),
    fun v g => z.2.2 (e.j v) (e.r v g))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rawThree : Three A V →ₗ[E] Three B V where
  toFun z := (fun g h l => z.1 (e.φ g) (e.φ h) (e.φ l),
    fun v g h l => z.2.1 (e.j v) (e.r v g) (e.r v h) (e.r v l),
    fun v g h => z.2.2 (e.j v) (e.r v g) (e.r v h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {L : Γ →* Module.End E V} {L' : G →* Module.End E V}
  (act : ∀ g, L' g = L (e.φ g))

include act in
theorem raw_bottom (x : V × (S → V)) :
    BarSymmetry.bottom B L' (e.rawZero (E := E) x).1 (e.rawZero (E := E) x).2 =
      e.rawOne (E := E) (BarSymmetry.bottom A L x.1 x.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext g
    simp [BarSymmetry.bottom,rawZero,rawOne,d0,act]
  · funext v g
    simp [BarSymmetry.bottom,rawZero,rawOne,d0,act,e.square]

include act in
theorem raw_diff (x : One A V) :
    diff B L' (e.rawOne (E := E) x) = e.rawTwo (E := E) (diff A L x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext g h
    simp [diff,rawOne,rawTwo,d1,act]
  · funext v g h
    simp [diff,rawOne,rawTwo,d1,act,e.square]
  · funext v g
    simp [diff,rawOne,rawTwo,d0,act,e.square]

include act in
theorem raw_upper (z : Two A V) :
    upper B L' (e.rawTwo (E := E) z) = e.rawThree (E := E) (upper A L z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext g h i
    simp [upper,rawTwo,rawThree,d2,act]
  · funext v g h i
    simp [upper,rawTwo,rawThree,d2,act,e.square]
  · funext v g h
    simp [upper,rawTwo,rawThree,d1,act,e.square]

section Products
variable [StarRing E] (f : Translation.Form E V)

include act in
theorem raw_left (z : Two A V) (x : One A V) :
    left B f L' (e.rawTwo (E := E) z) (e.rawOne (E := E) x) = e.top E (left A f L z x) := by
  apply Prod.ext
  · funext g h i
    simp [left,cup21,rawTwo,rawOne,top,act]
  · funext v g h
    simp [left,cup11,cup20,rawTwo,rawOne,top,act,e.square]

include act in
theorem raw_right (x : One A V) (z : Two A V) :
    right B f L' (e.rawOne (E := E) x) (e.rawTwo (E := E) z) = e.top E (right A f L x z) := by
  apply Prod.ext
  · funext g h i
    simp [right,cup12,rawTwo,rawOne,top,act]
  · funext v g h
    simp [right,cup02,cup11,rawTwo,rawOne,top,act,e.square]

end Products


variable {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {M : G → Filter G} {P : ∀ v, B.D v → Filter (B.D v)}
  (F : Diagram A L N O) (K : Diagram B L' M P)

/-- Positive terms are required to pull back only in the degrees used. -/
structure Fits : Prop where
  continuous : e.Continuous N O M P
  action : ∀ g, L' g = L (e.φ g)
  first : ∀ v, ∀ x ∈ (F.pos (e.j v)).u1, (fun g => x (e.r v g)) ∈ (K.pos v).u1
  second : ∀ v, ∀ z ∈ (F.pos (e.j v)).u2,
    (fun g h => z (e.r v g) (e.r v h)) ∈ (K.pos v).u2

def FitsBottom : Prop := ∀ v, (F.pos (e.j v)).u0 ≤ (K.pos v).u0
def FitsUpper : Prop := ∀ v, ∀ z ∈ (F.pos (e.j v)).u3,
  (fun g h l => z (e.r v g) (e.r v h) (e.r v l)) ∈ (K.pos v).u3

namespace Fits
variable {e F K} (C : e.Fits F K)

theorem first_mem (x : F.X) (C : e.Fits F K) : e.rawOne (E := E) x.val ∈ K.X := by
  obtain ⟨hc,hp⟩ := (F.mem_X _).mp x.property
  refine (K.mem_X _).mpr ⟨?_,fun v => C.first v _ (hp _)⟩
  exact fun g => (C.continuous.glob g).eventually (hc _)

theorem second_mem (z : F.Y) (C : e.Fits F K) : e.rawTwo (E := E) z.val ∈ K.Y := by
  obtain ⟨hc,hp,hl⟩ := (F.mem_Y _).mp z.property
  refine (K.mem_Y _).mpr ⟨?_,fun v => C.second v _ (hp _),?_⟩
  · intro g h
    obtain ⟨U,hU,V,hV,eq⟩ := hc (e.φ g) (e.φ h)
    exact ⟨e.φ ⁻¹' U,C.continuous.glob g hU,e.φ ⁻¹' V,C.continuous.glob h hV,
      fun _ hg _ hh => eq _ hg _ hh⟩
  · exact fun v g => (C.continuous.loc v g).eventually (hl _ _)

def one : F.X →ₗ[E] K.X :=
  ((e.rawOne (E := E)).comp F.X.subtype).codRestrict K.X (fun x => C.first_mem x)

def two : F.Y →ₗ[E] K.Y :=
  ((e.rawTwo (E := E)).comp F.Y.subtype).codRestrict K.Y (fun z => C.second_mem z)

theorem one_val (x : F.X) : (C.one x).val = e.rawOne (E := E) x.val := rfl

theorem two_val (z : F.Y) : (C.two z).val = e.rawTwo (E := E) z.val := rfl

theorem comm (x : F.X) : K.differential₁ (C.one x) = C.two (F.differential₁ x) :=
  Subtype.ext (e.raw_diff C.action x.val)

/-- Transport of actual cycles requires no positive-term input in
degree three. -/
theorem cycles (z : F.Y) (hz : F.differential₂ z = 0) : K.differential₂ (C.two z) = 0 := by
  rw [K.criterion,C.two_val,e.raw_upper C.action,(F.criterion z).mp hz,map_zero]

theorem cycles_of_criterion {U W : Type*} [AddCommGroup U] [Module E U]
    [AddCommGroup W] [Module E W] {g : F.Y →ₗ[E] U} {h : K.Y →ₗ[E] W}
    (src : ∀ z, g z = 0 ↔ upper A L z.val = 0)
    (dst : ∀ z, h z = 0 ↔ upper B L' z.val = 0)
    (z : F.Y) (hz : g z = 0) : h (C.two z) = 0 := by
  rw [dst,C.two_val,e.raw_upper C.action,(src z).mp hz,map_zero]


/-- The two optional endpoint maps. -/
def zero (bottom : e.FitsBottom F K) : F.B →ₗ[E] K.B :=
  ((e.rawZero (E := E)).comp F.B.subtype).codRestrict K.B
    (fun u => (K.mem_B _).mpr fun v => bottom v ((F.mem_B _).mp u.property _))

include C in
theorem upper_mem (high : e.FitsUpper F K) (z : F.Z) :
    e.rawThree (E := E) z.val ∈ K.Z := by
  obtain ⟨hc,hp,hl⟩ := (F.mem_Z _).mp z.property
  refine (K.mem_Z _).mpr ⟨?_,fun v => high v _ (hp _),?_⟩
  · intro g h i
    obtain ⟨U,hU,V,hV,W,hW,eq⟩ := hc (e.φ g) (e.φ h) (e.φ i)
    exact ⟨e.φ ⁻¹' U,C.continuous.glob g hU,e.φ ⁻¹' V,C.continuous.glob h hV,
      e.φ ⁻¹' W,C.continuous.glob i hW,fun _ hg _ hh _ hi => eq _ hg _ hh _ hi⟩
  · intro v g h
    obtain ⟨U,hU,V,hV,eq⟩ := hl (e.j v) (e.r v g) (e.r v h)
    exact ⟨e.r v ⁻¹' U,C.continuous.loc v g hU,e.r v ⁻¹' V,C.continuous.loc v h hV,
      fun _ hg _ hh => eq _ hg _ hh⟩

def three (high : e.FitsUpper F K) : F.Z →ₗ[E] K.Z :=
  ((e.rawThree (E := E)).comp F.Z.subtype).codRestrict K.Z (C.upper_mem high)

theorem comm_zero (bottom : e.FitsBottom F K) (u : F.B) :
    K.differential₀ (zero bottom u) = C.one (F.differential₀ u) :=
  Subtype.ext (e.raw_bottom C.action u.val)

theorem comm_two (high : e.FitsUpper F K) (z : F.Y) :
    K.differential₂ (C.two z) = C.three high (F.differential₂ z) :=
  Subtype.ext (e.raw_upper C.action z.val)

variable [StarRing E] (f : Translation.Form E V)

theorem left_comm (z : F.Y) (x : F.X) :
    left B f L' (C.two z).val (C.one x).val = e.top E (left A f L z.val x.val) :=
  e.raw_left C.action f _ _

theorem right_comm (x : F.X) (z : F.Y) :
    right B f L' (C.one x).val (C.two z).val = e.top E (right A f L x.val z.val) :=
  e.raw_right C.action f _ _

end Fits
end Selmer.ExcisionTrace.Arrow

#print axioms Selmer.ExcisionTrace.Arrow.Fits.comm_zero
#print axioms Selmer.ExcisionTrace.Arrow.Fits.comm
#print axioms Selmer.ExcisionTrace.Arrow.Fits.comm_two
#print axioms Selmer.ExcisionTrace.Arrow.Fits.cycles_of_criterion
#print axioms Selmer.ExcisionTrace.Arrow.Fits.left_comm
#print axioms Selmer.ExcisionTrace.Arrow.Fits.right_comm

