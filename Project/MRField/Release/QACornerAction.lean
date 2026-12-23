import MRField.Release.QACornerDefect
import MRChecks.Local

/-!
# Squarefree coefficient modules on the old face

Use exactly the subsets of J. The action lifts the residual action on
each coefficient by the product of the old linear character factors.
Opposite factors cancel separately in every coefficient of the pairing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace QACorner.Poly
open Finset MRChecks MRChecks.Action
variable {ι V W G : Type} [DecidableEq ι] {p : ℕ}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]

/-- A separate type prevents the pointwise G-action from shadowing the
twist on the old polynomial. -/
def Coeff (J : Finset ι) (V : Type) := ↥J.powerset → V

instance (J : Finset ι) : AddCommGroup (Coeff J V) :=
  inferInstanceAs (AddCommGroup (↥J.powerset → V))

instance (J : Finset ι) : Module (ZMod p) (Coeff J V) :=
  inferInstanceAs (Module (ZMod p) (↥J.powerset → V))

instance (J : Finset ι) [Finite V] : Finite (Coeff J V) :=
  inferInstanceAs (Finite (↥J.powerset → V))

def pack (J : Finset ι) (x : Finset ι → V) : Coeff J V := fun H => x H.val

def read (J H : Finset ι) : Coeff J V →+ V :=
  if h : H ⊆ J then AddMonoidHom.mk' (fun x : Coeff J V => (show ↥J.powerset → V from x) ⟨H,mem_powerset.mpr h⟩) (by intros; rfl)
  else 0

omit [Module (ZMod p) V] in
theorem coeff {J H : Finset ι} (x : Finset ι → V) (h : H ⊆ J) :
    read J H (pack J x) = x H := by rw [read,dite_eq_left h]; rfl

omit [Module (ZMod p) V] in
theorem ext {J : Finset ι} {x y : Coeff J V} (h : ∀ H ⊆ J, read J H x = read J H y) :
    x = y := by
  funext H
  have hi := mem_powerset.mp H.prop
  have e := h H.val hi
  rw [read,dite_eq_left hi] at e
  exact e

theorem adjust_apply (d : ZMod p) (i : ι) (X : Finset ι → V) (H : Finset ι) :
    adjust 0 d i X H = X H + if i ∈ H then d • X (H.erase i) else 0 := by
  by_cases h : i ∈ H <;> simp [adjust,h]

theorem commute (a b : ZMod p) (i j : ι) (X : Finset ι → V) :
    adjust 0 a i (adjust 0 b j X) = adjust 0 b j (adjust 0 a i X) := by
  funext H
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ H <;> simp [adjust_apply,hi,add_right_comm]
  by_cases hi : i ∈ H <;> by_cases hj : j ∈ H <;>
    simp [adjust_apply,hi,hj,h,Ne.symm h,smul_add]
  rw [erase_right_comm,smul_comm a b]
  abel

theorem pass (a : ι → ZMod p) (d : ZMod p) (i : ι) (l : List ι) (X : Finset ι → V) :
    act 0 a l (adjust 0 d i X) = adjust 0 d i (act 0 a l X) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [act,ih,commute,act]

theorem join (a b : ι → ZMod p) (l : List ι) (X : Finset ι → V) :
    act 0 (a+b) l X = act 0 a l (act 0 b l X) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [act,ih,act,act,pass]
    funext H
    by_cases hi : i ∈ H <;> simp [adjust_apply,hi,add_smul,add_comm,add_left_comm]

theorem congr {J : Finset ι} {a b : ι → ZMod p} {X Y : Finset ι → V}
    (l : List ι) (ha : ∀ i ∈ J, a i = b i)
    (hX : ∀ H ⊆ J, X H = Y H) {H : Finset ι} (hh : H ⊆ J) :
    act 0 a l X H = act 0 b l Y H := by
  induction l generalizing H with
  | nil => exact hX _ hh
  | cons i l ih =>
    rw [act,act,adjust_apply,adjust_apply,ih hh]
    split
    · rename_i h
      rw [ha i (hh h),ih ((erase_subset _ _).trans hh)]
    · rfl

theorem zero_act (l : List ι) (X : Finset ι → V) : act 0 (0 : ι → ZMod p) l X = X := by
  induction l with
  | nil => rfl
  | cons i l ih => funext H; simp [act,adjust_apply,ih]

theorem map_act (l : List ι) (a : ι → ZMod p) (X : Finset ι → V) (f : V →+ W) :
    (fun H => f (act 0 a l X H)) = act 0 a l (fun H => f (X H)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext H
    rw [act,act,adjust_apply,adjust_apply,map_add,congrFun ih H]
    split
    · rw [ZMod.map_smul,congrFun ih]
    · rw [map_zero]

theorem add_act (l : List ι) (a : ι → ZMod p) (X Y : Finset ι → V) :
    act 0 a l (X+Y) = act 0 a l X + act 0 a l Y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext H
    by_cases hi : i ∈ H <;> simp [act,ih,adjust_apply,hi,smul_add]
    abel

theorem cancel (B : V →+ W →+ ZMod p) (I : Finset ι) (i : ι) (a : ZMod p)
    (X : Finset ι → V) (Y : Finset ι → W) :
    Local.top B I (adjust 0 a i X) (adjust 0 (-a) i Y) = Local.top B I X Y := by
  by_cases hi : i ∈ I
  · let S := I.erase i
    have hs : i ∉ S := notMem_erase _ _
    have e : I = insert i S := (insert_erase hi).symm
    rw [e]
    unfold Local.top
    rw [sum_powerset_insert hs,sum_powerset_insert hs,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun H hh => ?_
    have h := notMem_mono (mem_powerset.mp hh) hs
    have k : i ∉ S \ H := notMem_mono sdiff_subset hs
    rw [insert_sdiff_of_notMem S h,insert_sdiff_insert,sdiff_insert_of_notMem hs]
    simp only [adjust_apply, h, k, mem_insert_self, ↓reduceIte,erase_insert h,erase_insert k,add_zero,
      map_add,AddMonoidHom.add_apply,neg_smul,map_neg,ZMod.map_smul,AddMonoidHom.smul_apply]
    abel
  · refine sum_congr rfl fun H hh => ?_
    simp [adjust_apply,notMem_mono (mem_powerset.mp hh) hi,notMem_mono sdiff_subset hi]

theorem dual (B : V →+ W →+ ZMod p) (I : Finset ι) (l : List ι) (a b : ι → ZMod p)
    (opp : ∀ i ∈ l, b i = -a i) (X : Finset ι → V) (Y : Finset ι → W) :
    Local.top B I (act 0 a l X) (act 0 b l Y) = Local.top B I X Y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [act,act,opp i List.mem_cons_self,cancel]
    exact ih (fun j hj => opp _ (List.mem_cons_of_mem _ hj))

variable [Group G] [DistribMulAction G V] (J : Finset ι) (ψ : G → ι → ZMod p)

def rotate (g : G) (x : Coeff J V) : Coeff J V :=
  pack J (act 0 (ψ g) J.toList (fun H => g • read J H x))

abbrev action (law : ∀ g h, ψ (g*h) = ψ g + ψ h) : DistribMulAction G (Coeff J V) where
  smul := rotate J ψ
  one_smul x := by
    have hz : ψ 1 = 0 := by
      have e := law 1 1
      rw [one_mul] at e
      exact (add_left_cancel (show ψ 1 + ψ 1 = ψ 1 + 0 by rw [← e, add_zero]))
    apply ext
    intro H hh
    change read J H (rotate J ψ 1 x) = _
    rw [rotate,coeff _ hh,hz,zero_act,one_smul]
  mul_smul g h x := by
    apply ext
    intro H hh
    change read J H (rotate J ψ (g*h) x) = read J H (rotate J ψ g (rotate J ψ h x))
    rw [rotate,rotate,rotate,coeff _ hh,coeff _ hh,law,join]
    simp only [mul_smul]
    let f : V →+ V := AddMonoidHom.mk' (fun v => g • v) (smul_add g)
    refine congr (J := J) _ (fun _ _ => rfl) ?_ hh
    intro I hi
    rw [coeff _ hi]
    exact congrFun (map_act J.toList (ψ h) (fun I => h • read J I x) f).symm I
  smul_add g x y := by
    change rotate J ψ g (x + y) = rotate J ψ g x + rotate J ψ g y
    have e : (fun H => g • read J H (x+y)) =
        (fun H => g • read J H x) + (fun H => g • read J H y) := by
      funext H
      rw [map_add,smul_add,Pi.add_apply]
    rw [rotate,rotate,rotate,e,add_act]
    rfl
  smul_zero g := by
    change rotate J ψ g (0 : Coeff J V) = 0
    have e : rotate J ψ g (0 : Coeff J V) = rotate J ψ g 0 + rotate J ψ g 0 := by
      unfold rotate
      rw [← show ∀ X Y : Finset ι → V, pack J (X+Y) = pack J X + pack J Y from
        fun _ _ => rfl,← add_act]
      simp only [map_zero,smul_zero,show (fun _ : Finset ι => (0 : V)) = 0 from rfl,add_zero]
    exact add_left_cancel (show rotate J ψ g 0 + rotate J ψ g (0 : Coeff J V) =
      rotate J ψ g 0 + 0 by rw [← e,add_zero])

end QACorner.Poly
#print axioms QACorner.Poly.action
#print axioms QACorner.Poly.dual
