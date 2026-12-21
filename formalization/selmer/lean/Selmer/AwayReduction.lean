import Selmer.AwaySilent

/-!
# A common lattice from good reduction

At a changing prime the original variety may have good reduction even
when later twists do not. Use the same reduction input as at an omitted
good prime. Only the formal kernel and finiteness over the extension of
residue degree p are needed for the switch argument.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Away

variable {A : Type*} [AddCommGroup A] (U : AddSubgroup A) (φ : AddMonoid.End A)
    (stable : ∀ x ∈ U, φ x ∈ U)
    {p : ℕ} (hp : Irreducible p) (cyc : (φ+1)^p = 1)

def restrictEnd : AddMonoid.End U where
  toFun x := ⟨φ x.val,stable _ x.property⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x.val y.val)

include hp cyc stable in
theorem p_division (x : A) (hx : x ∈ U) :
    ∃ y ∈ U, p • y = (φ^p) x := by
  let T := restrictEnd U φ stable
  have power (n : ℕ) (z : U) : (((T+1)^n) z).val = ((φ+1)^n) z.val := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact congrArg (φ+1 : AddMonoid.End A) ih
  have root : (T+1)^p=1 := by
    apply AddMonoidHom.ext
    intro z
    apply Subtype.ext
    rw [power,cyc]
    rfl
  have val (n : ℕ) (z : U) : ((T^n) z).val = (φ^n) z.val := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      exact congrArg φ ih
  obtain ⟨y,eq⟩ := Wild.cyclotomic_power hp T root (⟨x,hx⟩ : U)
  exact ⟨y.val,y.property,(congrArg Subtype.val eq).trans (val _ _)⟩

include hp cyc stable in
theorem p_unique
    (inj : ∀ x ∈ U, φ x = 0 → x = 0)
    (surj : ∀ x ∈ U, ∃ y ∈ U, φ y = x) (x : A) (hx : x ∈ U) :
    ∃! y : A, y ∈ U ∧ p • y = x := by
  have onto (n : ℕ) : ∃ y ∈ U, (φ ^ n) y = x := by
    induction n with
    | zero => exact ⟨x,hx,by rw [pow_zero]; rfl⟩
    | succ n ih =>
      obtain ⟨y,hy,eq⟩ := ih
      obtain ⟨z,hz,h⟩ := surj y hy
      exact ⟨z,hz,by rw [pow_succ]; exact (congrArg (φ ^ n) h).trans eq⟩
  have kernel (n : ℕ) (y : A) (hy : y ∈ U) (h : (φ ^ n) y = 0) : y = 0 := by
    induction n generalizing y with
    | zero => rw [pow_zero] at h; exact h
    | succ n ih =>
      rw [pow_succ] at h
      exact inj y hy (ih _ (stable _ hy) h)
  obtain ⟨z,hz,h⟩ := onto p
  obtain ⟨y,hy,eq⟩ := p_division U φ stable hp cyc z hz
  rw [h] at eq
  refine ⟨y,⟨hy,eq⟩,?_⟩
  rintro w ⟨hw,e⟩
  let V := (p : AddMonoid.End A).ker
  have acts (a : A) (ha : a ∈ V) : φ a ∈ V := by
    change p • φ a = 0
    rw [← map_nsmul,show p • a = 0 from ha,map_zero]
  have mem : w-y ∈ V := by
    change p • (w-y) = 0
    rw [smul_sub,e,eq,sub_self]
  obtain ⟨b,hb,hb'⟩ := p_division V φ acts hp cyc (w-y) mem
  exact sub_eq_zero.mp (kernel p _ (U.sub_mem hw hy) (hb'.symm.trans hb))

end Selmer.KummerPreimage.Away

#print axioms Selmer.KummerPreimage.Away.p_unique

namespace Selmer.GoodPlace.Reduction
open KummerPreimage SwitchRing

variable {G A B R D ι : Type*} [Group G] [AddCommGroup A] [AddCommGroup B]
    [CommRing R] [AddCommGroup D] [Module R D]
    {N : G → Filter G} {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
    {E : Embedding J M} {π : R} {I : Subgroup G}
    {F : Wild.Division π N E} (C : Reduction F I B)
    {p : ℕ} [NeZero p] (ν : G →* Switches ι p)

theorem iterate (a : A) (n : ℕ) :
    C.red (M (C.frLift ^ n) a) = (C.fr ^ n) (C.red a) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,map_one]; rfl
  | succ n ih =>
    rw [pow_succ',map_mul,pow_succ']
    exact (C.action _).trans (congrArg C.fr ih)

theorem stable_formal (gen : Generates N I C.frLift) (g : G) (x : A) (hx : x ∈ C.red.ker) :
    M g x ∈ C.red.ker := by
  obtain ⟨n,u,hu,h⟩ := gen g _ (F.orbit x g)
  change C.red (M g x) = 0
  rw [← show M (C.frLift^n * u) x = M g x from h,map_mul]
  change C.red (M (C.frLift^n) (M u x)) = 0
  rw [C.iterate,C.unram u hu,show C.red x = 0 from hx,map_zero]

theorem finite_split (fin : Finite {b : B // (C.fr ^ p) b = b}) :
    (Set.range fun x : Away.splitPoints ν M => (QuotientAddGroup.mk' C.red.ker) x.val).Finite := by
  let q := QuotientAddGroup.quotientKerEquivRange C.red
  let f : (A ⧸ C.red.ker) → B := fun t => (q t).val
  have inj : Function.Injective f := Subtype.val_injective.comp q.injective
  apply Set.Finite.of_finite_image _ inj.injOn
  apply (Set.finite_range (fun x : {b : B // (C.fr ^ p) b = b} => x.val)).subset
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  have fixed : M (C.frLift ^ p) x.val = x.val :=
    x.property (⟨C.frLift ^ p,by change ν _ = 1; rw [map_pow,switches_pow]⟩ : ν.ker)
  exact ⟨⟨C.red x.val,(C.iterate _ _).symm.trans (congrArg C.red fixed)⟩,rfl⟩

def common (gen : Generates N I C.frLift) (fin : Finite {b : B // (C.fr ^ p) b = b})
    (hp : Irreducible p) (cyc : (F.φ+1)^p=1) :
    Away.Common ν M F.φ where
  U := C.red.ker
  finite := C.finite_split ν fin
  action := C.stable_formal gen
  stable x hx := by
    change C.red (F.φ x) = 0
    rw [C.compat,show C.red x = 0 from hx,map_zero]
  divide := Away.p_unique _ _ (by
    intro x hx
    change C.red (F.φ x) = 0
    rw [C.compat,show C.red x = 0 from hx,map_zero]) hp cyc C.formal_inj C.formal_surj

end Selmer.GoodPlace.Reduction

#print axioms Selmer.GoodPlace.Reduction.common
