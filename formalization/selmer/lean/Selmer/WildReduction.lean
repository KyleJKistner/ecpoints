import Selmer.KummerPreimage
import Selmer.OrdinaryControl

/-!
# Division points and descent across a ramified splitting field

Use the geometric isogeny φ lifting π and its reduction σ over a normal
subgroup H. Reduction need only be equivariant over H. A division point
for a Kummer class reduces to a primitive in the ordinary quotient after
subtracting a fixed point of the special fibre. Only lifting on ker σ is
required. No unramifiedness assumption is made on the splitting field.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Wild
open Filter Primitive Bar ContinuousFibre FibreSubgroup

variable {G R D A : Type*} [Group G] [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup A] {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
  {N : G → Filter G} {π : R} {E : Embedding J M}

/-- The finite subcover property expressed with the given neighbourhood filters. -/
def Compact (N : G → Filter G) : Prop :=
  ∀ U : G → Set G, (∀ g, U g ∈ N g) → ∃ s : Finset G, ∀ h, ∃ g ∈ s, h ∈ U g

omit [Group G] in
theorem bounded (comp : Compact N) (primary : ∀ x : D, ∃ n : ℕ, π ^ n • x = 0)
    {b : G → D} (lc : LC₁ N b) : ∃ n : ℕ, ∀ g, π ^ n • b g = 0 := by
  choose e he using primary
  obtain ⟨s,hs⟩ := comp (fun g => {h | b h = b g}) lc
  refine ⟨s.sup (fun g => e (b g)),fun g => ?_⟩
  obtain ⟨h,hh,hg⟩ := hs g
  have hle := Finset.le_sup (f := fun g => e (b g)) hh
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hle
  rw [show b g = b h from hg,hm,add_comm,pow_add,mul_smul,he,smul_zero]

/-- Descent of a primitive modulo W. A residual correction vanishing on H
has values fixed modulo W by H, by comparing hg with g(g⁻¹hg). -/
theorem restrict_injective (H : Subgroup G) [H.Normal] (W : Submodule R D)
    (stable : ∀ g x, x ∈ W → J g x ∈ W)
    (fixed : ∀ x, (∀ h : H, J h.val x - x ∈ W) → x ∈ W)
    (b : G → D) (closed : d1 J b = 0) (trivial : ∀ h : H, b h.val ∈ W) :
    ∀ g, b g ∈ W := by
  have coc (g h : G) : b (g*h) = J g (b h) + b g := by
    have e : J g (b h) - b (g*h) + b g = 0 := congrFun (congrFun closed g) h
    rw [sub_add_eq_add_sub,sub_eq_zero] at e
    exact e.symm
  intro g
  apply fixed
  intro h
  let k : H := ⟨g⁻¹ * h.val * g, (inferInstance : H.Normal).conj_mem' h.val h.property g⟩
  have prod : h.val * g = g * k.val := by
    change _ = g * (g⁻¹ * h.val * g)
    rw [mul_assoc g⁻¹,mul_inv_cancel_left]
  have eq := congrArg b prod
  rw [coc,coc] at eq
  have e : J h.val (b g) - b g = J g (b k.val) - b h.val := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact eq
  rw [e]
  exact W.sub_mem (stable g _ (trivial k)) (trivial h)

/-- One isogeny on geometric points, and its action on the torsion group.
Only its first kernel needs to be given geometrically. -/
structure Division (π : R) (N : G → Filter G) (E : Embedding J M) where
  φ : AddMonoid.End A
  onto : Function.Surjective φ
  commute : ∀ g x, φ (M g x) = M g (φ x)
  orbit : ∀ x, LC₁ N (fun g => M g x)
  scalar : ∀ x, φ (E.i x) = E.i (π • x)
  kernel : ∀ x, φ x = 0 → ∃ y, E.i y = x
  primary : ∀ x : D, ∃ n : ℕ, π ^ n • x = 0

variable {B : Type*} [AddCommGroup B] {H : Subgroup G} {W : Submodule R D}
  {F : Division π N E}

/-- Special fibre data in the splitting field. W is the ordinary kernel.
The last condition involves only points killed by one isogeny. -/
structure Reduction (F : Division π N E) (H : Subgroup G) (B : Type*)
    [AddCommGroup B] (W : Submodule R D) where
  red : A →+ B
  σ : AddMonoid.End B
  t : H →* AddMonoid.End B
  equiv : ∀ h : H, ∀ x, red (M h.val x) = t h (red x)
  compat : ∀ x, red (F.φ x) = σ (red x)
  commute : ∀ h x, σ (t h x) = t h (σ x)
  finite : Finite {x : B // ∀ h, t h x = x}
  fixed : ∀ x, (∀ h, t h x = x) → σ x = 0 → x = 0
  stable : ∀ g x, x ∈ W → J g x ∈ W
  formal : ∀ x, x ∈ W ↔ red (E.i x) = 0
  lift : ∀ y, σ y = 0 → ∃ x, π • x = 0 ∧ red (E.i x) = y

namespace Reduction
variable (C : Reduction F H B W)

theorem step (x : D) : C.red (E.i (π • x)) = C.σ (C.red (E.i x)) := by
  rw [← F.scalar,C.compat]

theorem iterate (n : ℕ) (x : D) :
    C.red (E.i (π ^ n • x)) = (C.σ ^ n) (C.red (E.i x)) := by
  induction n with
  | zero => rw [pow_zero,one_smul,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',mul_smul,C.step,ih,pow_succ']
    rfl

theorem fixed_zero (n : ℕ) (x : B) (hx : ∀ h, C.t h x = x)
    (hk : (C.σ ^ n) x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => rw [pow_zero] at hk; exact hk
  | succ n ih =>
    rw [pow_succ] at hk
    exact C.fixed x hx (ih (C.σ x) (fun h => by rw [← C.commute,hx]) hk)

include C in
theorem no_invariants (x : D) (hx : ∀ h : H, J h.val x - x ∈ W) : x ∈ W := by
  obtain ⟨n,hn⟩ := F.primary x
  apply (C.formal x).mpr
  apply C.fixed_zero n
  · intro h
    have e := (C.formal _).mp (hx h)
    rw [map_sub,E.act,map_sub,C.equiv,sub_eq_zero] at e
    exact e
  · rw [← C.iterate,hn,map_zero,map_zero]

/-- On the finite fixed group, injectivity on the residual kernel
already supplies divisions by every power. -/
theorem fixed_divide (n : ℕ) (x : B) (hx : ∀ h, C.t h x = x) :
    ∃ y, (∀ h, C.t h y = y) ∧ (C.σ ^ n) y = x := by
  let U := {x : B // ∀ h, C.t h x = x}
  letI : Finite U := C.finite
  let f : U → U := fun u => ⟨C.σ u.val,fun h => by rw [← C.commute,u.property]⟩
  have inj : Function.Injective f := by
    intro u v e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply C.fixed
    · intro h
      rw [map_sub,u.property,v.property]
    · rw [map_sub,sub_eq_zero]
      exact congrArg Subtype.val e
  induction n with
  | zero => exact ⟨x,hx,by rw [pow_zero]; rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,ey⟩ := ih
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj ⟨y,hy⟩
    refine ⟨u.val,u.property,?_⟩
    rw [pow_succ]
    change (C.σ ^ n) (C.σ u.val) = x
    rw [show C.σ u.val = y from congrArg Subtype.val hu,ey]

variable (divide : ∀ x : D, ∃ y, π • y = x)

include divide in
theorem lift_power (n : ℕ) (y : B) (hy : (C.σ ^ n) y = 0) :
    ∃ x, π ^ n • x = 0 ∧ C.red (E.i x) = y := by
  induction n generalizing y with
  | zero =>
    rw [pow_zero] at hy
    exact ⟨0,smul_zero _,by rw [map_zero,map_zero]; exact hy.symm⟩
  | succ n ih =>
    rw [pow_succ] at hy
    obtain ⟨x,hx,ex⟩ := ih (C.σ y) hy
    obtain ⟨z,rfl⟩ := divide x
    rw [C.step] at ex
    obtain ⟨u,hu,eu⟩ := C.lift (y - C.red (E.i z)) (by rw [map_sub,ex,sub_self])
    exact ⟨u + z,by rw [pow_succ,mul_smul,smul_add,hu,zero_add,hx],
      by rw [map_add,map_add,eu,sub_add_cancel]⟩

include C divide in
theorem formal_divide (x : D) (hx : x ∈ W) : ∃ y ∈ W, π • y = x := by
  obtain ⟨z,rfl⟩ := divide x
  have e := (C.formal _).mp hx
  rw [C.step] at e
  obtain ⟨u,hu,eu⟩ := C.lift _ e
  exact ⟨z-u,(C.formal _).mpr (by rw [map_sub,map_sub,eu,sub_self]),
    by rw [smul_sub,hu,sub_zero]⟩

include C divide in
theorem formal_power (n : ℕ) (x : D) (hx : x ∈ W) : ∃ y ∈ W, π ^ n • y = x := by
  induction n with
  | zero => exact ⟨x,hx,by rw [pow_zero,one_smul]⟩
  | succ n ih =>
    obtain ⟨y,hy,rfl⟩ := ih
    obtain ⟨z,hz,rfl⟩ := C.formal_divide divide y hy
    exact ⟨z,hz,by rw [pow_succ,mul_smul]⟩

include C divide in
/-- The reduction of a division point gives a primitive over H. Its
σⁿ-multiple is fixed, so we first subtract a fixed σⁿ-division point. -/
theorem restricted (b : G → D) (n : ℕ) (hb : ∀ g, π ^ n • b g = 0)
    (geom : Principal M (E.i ∘ b)) :
    ∃ y : D, ∀ h : H, b h.val - d0 J y h.val ∈ W := by
  obtain ⟨a,ha⟩ := geom
  have pow (h : H) (k : ℕ) (w : B) : (C.σ ^ k) (C.t h w) = C.t h ((C.σ ^ k) w) := by
    induction k with
    | zero => rw [pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ']
      change C.σ ((C.σ ^ k) (C.t h w)) = C.t h (C.σ ((C.σ ^ k) w))
      rw [ih,C.commute]
  have red (h : H) : C.t h (C.red a) - C.red a = C.red (E.i (b h.val)) := by
    rw [← C.equiv,← map_sub]
    exact congrArg C.red (congrFun ha h.val)
  have fix (h : H) : C.t h ((C.σ ^ n) (C.red a)) = (C.σ ^ n) (C.red a) := by
    rw [← pow,← sub_eq_zero,← map_sub,red,← C.iterate,hb,map_zero,map_zero]
  obtain ⟨u,hu,eu⟩ := C.fixed_divide n _ fix
  obtain ⟨x,_,ex⟩ := C.lift_power divide n (C.red a - u) (by rw [map_sub,eu,sub_self])
  refine ⟨x,fun h => (C.formal _).mpr ?_⟩
  rw [map_sub,d0,map_sub,map_sub,E.act,map_sub,C.equiv,ex,map_sub,hu,← red]
  abel

include C divide in
/-- The actual geometric principality condition implies ordinary membership.
Restriction is used only after reducing the geometric primitive. -/
theorem inclusion [H.Normal] (comp : Compact N) (b : cycles J N)
    (geom : Principal M (E.i ∘ b.val)) :
    ∃ y, ∀ g, b.val g - d0 J y g ∈ W := by
  obtain ⟨n,hn⟩ := bounded comp F.primary b.property.1
  obtain ⟨y,hy⟩ := C.restricted divide b.val n hn geom
  refine ⟨y,restrict_injective H W C.stable C.no_invariants (b.val - d0 J y) ?_ hy⟩
  change coboundary J (b.val - d0 J y) = 0
  rw [map_sub,show coboundary J b.val = 0 from b.property.2,
    show coboundary J (d0 J y) = 0 from d1_d0 J y,sub_zero]

end Reduction
end Selmer.KummerPreimage.Wild

#print axioms Selmer.KummerPreimage.Wild.bounded
#print axioms Selmer.KummerPreimage.Wild.restrict_injective
#print axioms Selmer.KummerPreimage.Wild.Reduction.no_invariants
#print axioms Selmer.KummerPreimage.Wild.Reduction.fixed_divide
#print axioms Selmer.KummerPreimage.Wild.Reduction.lift_power
#print axioms Selmer.KummerPreimage.Wild.Reduction.formal_power
#print axioms Selmer.KummerPreimage.Wild.Reduction.restricted
#print axioms Selmer.KummerPreimage.Wild.Reduction.inclusion
