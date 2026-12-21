import Selmer.FrameAugment

/-!
# The geometric tower on zero-sum tuples of points

The kernel of the root minus one consists exactly of constant tuples
from the original p-torsion. A coordinatewise p-division can be corrected
at a single position to give a division of the zero-sum tuple. The
geometric input on the augmented group follows from the untwisted action.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic.Augment
open KummerPreimage Primitive Filter

variable {J k A : Type} [CommRing J] [StarRing J] [Field k] {p : ℕ} [NeZero p]
  {C : Cyclo.Data J k p} {E : Type*} [AddCommGroup E] [AddCommGroup A] [Module C.order A]
  (U : Augment C E A)

include U in
theorem divisible (div : ∀ x : E, ∃ y, p • y = x) (a : A) : ∃ b, p • b = a := by
  choose y hy using fun i => div (U.coord a i)
  let s := ∑ i, y i
  have killed : p • s = 0 := by
    unfold s
    rw [Finset.smul_sum]
    simp only [hy,U.sum_zero]
  let z : Fin p → E := fun i => y i - if i = 0 then s else 0
  have zero : ∑ i, z i = 0 := by
    unfold z
    rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
    exact sub_self s
  obtain ⟨b,hb⟩ := U.onto z zero
  refine ⟨b,U.inj ?_⟩
  rw [map_nsmul,hb]
  funext i
  simp only [Pi.smul_apply,z,smul_sub,smul_ite,killed,smul_zero,ite_self,sub_zero,hy]

variable {Γ : Type*} [Group Γ] {N : Γ → Filter Γ} (M : Γ →* AddMonoid.End A)
  (H : Γ →* AddMonoid.End E)
  (hp : Irreducible p) (size : Nat.card k = p) (comp : Complete C.π)
  (div : ∀ x : E, ∃ y, p • y = x)
  (orb : ∀ x, LC₁ N (fun g => H g x))
  (act : ∀ g a i, U.coord (M g a) i = H g (U.coord a i))

include act in
theorem commute (g : Γ) (a : A) :
    M g (C.rootInOrder • a) = C.rootInOrder • M g a := by
  apply U.inj
  funext i
  rw [act,U.root,U.root,act]

include orb act in
theorem orbit (a : A) : LC₁ N (fun g => M g a) := by
  intro g
  have aux (s : Finset (Fin p)) :
      ∀ᶠ h in N g, ∀ i ∈ s, H h (U.coord a i) = H g (U.coord a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s _ ih =>
      exact ((orb (U.coord a i) g).and ih).mono fun _ e => by simpa using e
  refine (aux Finset.univ).mono fun h e => U.inj ?_
  funext i
  rw [act,act]
  exact e i (Finset.mem_univ _)

/-- The entrywise action preserves the zero-sum relation. -/
theorem sum_action (g : Γ) (a : A) : ∑ i, H g (U.coord a i) = 0 := by
  rw [← map_sum,U.sum_zero,map_zero]

def onTuple (g : Γ) : AddMonoid.End A where
  toFun a := (U.onto _ (U.sum_action H g a)).choose
  map_zero' := by
    apply U.inj
    rw [(U.onto _ (U.sum_action H g 0)).choose_spec,map_zero]
    funext i
    simp
  map_add' a b := by
    apply U.inj
    rw [(U.onto _ (U.sum_action H g (a+b))).choose_spec,map_add,map_add,
      (U.onto _ (U.sum_action H g a)).choose_spec,(U.onto _ (U.sum_action H g b)).choose_spec]
    funext i
    simp only [map_add,Pi.add_apply]

theorem onTuple_apply (g : Γ) (a : A) (i : Fin p) :
    U.coord (U.onTuple H g a) i = H g (U.coord a i) :=
  congrFun (U.onto _ (U.sum_action H g a)).choose_spec i

def action : Γ →* AddMonoid.End A where
  toFun := U.onTuple H
  map_one' := by
    apply AddMonoidHom.ext
    intro a
    apply U.inj
    funext i
    rw [U.onTuple_apply,map_one]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro a
    apply U.inj
    funext i
    change U.coord (U.onTuple H (g*h) a) i =
      U.coord (U.onTuple H g (U.onTuple H h a)) i
    rw [U.onTuple_apply,U.onTuple_apply,U.onTuple_apply,map_mul]
    rfl

theorem action_apply (g : Γ) (a : A) (i : Fin p) :
    U.coord (U.action H g a) i = H g (U.coord a i) :=
  U.onTuple_apply H g a i

variable [Finite k]

theorem fixed_iff (a : A) :
    a ∈ ((C.integralOrder hp size).isogeny A).ker ↔ ∀ i, U.coord a i = U.coord a 0 := by
  rw [AddMonoidHom.mem_ker]
  change (C.rootInOrder - 1) • a = 0 ↔ _
  rw [sub_smul,one_smul,sub_eq_zero]
  constructor
  · intro fixed
    have h (n : ℕ) : U.coord a (n : Fin p) = U.coord a 0 := by
      induction n with
      | zero => rw [Nat.cast_zero]
      | succ n ih =>
        rw [Nat.cast_succ,← U.root,fixed,ih]
    intro i
    have e : (i.val : Fin p) = i := Fin.ext ((Fin.val_natCast _ _).trans
      (Nat.mod_eq_of_lt i.isLt))
    exact e ▸ h i.val
  · intro const
    apply U.inj
    funext i
    rw [U.root,const (i+1),const i]

def evaluate : ((C.integralOrder hp size).isogeny A).ker →+ (p : AddMonoid.End E).ker where
  toFun a := ⟨U.coord a.val 0,by
    rw [AddMonoidHom.mem_ker,AddMonoid.End.natCast_apply]
    have h := U.sum_zero a.val
    have e := (U.fixed_iff hp size _).mp a.property
    simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at h
    exact h⟩
  map_zero' := Subtype.ext (congrFun (map_zero U.coord) 0)
  map_add' a b := Subtype.ext (congrFun (map_add U.coord a.val b.val) 0)

theorem evaluate_bijective : Function.Bijective (U.evaluate hp size) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply U.inj
    funext i
    rw [(U.fixed_iff hp size _).mp a.property i,(U.fixed_iff hp size _).mp b.property i]
    exact congrArg Subtype.val h
  · intro x
    have killed : p • x.val = 0 := (AddMonoidHom.mem_ker.mp x.property)
    have s : ∑ _i : Fin p, x.val = 0 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,killed]
    obtain ⟨a,ha⟩ := U.onto _ s
    have mem : a ∈ ((C.integralOrder hp size).isogeny A).ker :=
      (U.fixed_iff hp size _).mpr fun i => by rw [ha]
    exact ⟨⟨a,mem⟩,Subtype.ext (congrFun ha 0)⟩

def evalEquiv : ((C.integralOrder hp size).isogeny A).ker ≃+ (p : AddMonoid.End E).ker :=
  AddEquiv.ofBijective (U.evaluate hp size) (U.evaluate_bijective hp size)

variable (b₀ : (Two → k) ≃+ (p : AddMonoid.End E).ker)

def geometric : C.Geometric M N Two where
  prime := hp
  size := size
  complete := comp
  commute := U.commute M H act
  orbit := U.orbit M H orb act
  divisible := U.divisible div
  first := b₀.trans (U.evalEquiv hp size).symm

theorem geometric_first (v : Two → k) (i : Fin p) :
    U.coord ((U.geometric M H hp size comp div orb act b₀).first v).val i = (b₀ v).val := by
  let a := (U.evalEquiv hp size).symm (b₀ v)
  change U.coord a.val i = _
  rw [(U.fixed_iff hp size _).mp a.property i]
  exact congrArg Subtype.val ((U.evalEquiv hp size).apply_symm_apply (b₀ v))

end Selmer.SwitchRing.Frame.Arithmetic.Augment

#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.divisible
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.evaluate_bijective
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.geometric
#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.geometric_first

#print axioms Selmer.SwitchRing.Frame.Arithmetic.Augment.action_apply
