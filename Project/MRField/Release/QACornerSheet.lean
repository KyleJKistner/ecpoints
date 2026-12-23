import MRField.Release.QACornerCore
import MRChecks.Fresh

/-!
# The squarefree coefficients of an old sheet

At a selected inertia element the residual action on the underlying
module is trivial. The only possible twist is the specified parameter.
This is enough to recover the shift law, including on indices outside J.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace QACorner
open Finset MRChecks MRChecks.Cochains MRChecks.Action MRChecks.Expansion
open MRChecks.Inertia MRChecks.Directions MRChecks.Fresh
variable {ι R G U U' V W T T' : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J G U} {F' : Facets π z J G U'} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] (X : Levels F s V T)
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    [AddCommGroup T'] [DistribMulAction G T'] (Y : Levels F' s W T')
    (B : V →+ W →+ ZMod p)

omit [DistribMulAction G V] in
theorem single_act (a : ι → ZMod p) (l : List ι) (d : ZMod p) (i : ι)
    (u : Finset ι → V) (hl : l.Nodup)
    (e : ∀ j ∈ l, a j = if i = j then d else 0) :
    act 0 a l u = if i ∈ l then adjust 0 d i u else u := by
  induction l with
  | nil => simp [act]
  | cons j l ih =>
    obtain ⟨notin,nodup⟩ := List.nodup_cons.mp hl
    rw [act,ih nodup (fun k hk => e k (List.mem_cons_of_mem _ hk)),e j (by simp)]
    by_cases h : i = j
    · subst j
      simp [notin]
    · funext H
      simp [h,Poly.adjust_apply]

omit [DecidableEq ι] in
theorem fixes_of_trivial (τ : ι → G) (h : ∀ i, ∀ x : V, τ i • x = x) :
    fixes τ V := by
  intro i g x
  have inv (v : V) : (τ i)⁻¹ • v = v := by
    exact (h i _).symm.trans (smul_inv_smul (τ i) v)
  rw [Cochains.comm,mul_smul,mul_smul,mul_smul,h,inv,smul_inv_smul]

namespace Levels


theorem old_coeff (g : G) {I : Finset ι} (hi : I ⊆ J) :
    Poly.read J I (X.oldVector g) = X.red (F.raw g I) :=
  Poly.coeff (X.red ∘ F.raw g) hi

theorem comm_fixes (τ : ι → G) (triv : ∀ i, ∀ x : V, τ i • x = x) :
    letI := X.oldAction
    fixes τ (Poly.Coeff J V) := by
  let ax := X.oldAction
  intro i g u
  have e := congrArg (F.digit s) (comm_mul (τ i) g)
  simp only [F.add X.zero,add_comm (F.digit s (τ i)) (F.digit s g)] at e
  have zero := add_right_cancel (e.trans (zero_add _).symm)
  apply Poly.ext
  intro I hi
  have eq := X.read_action (Cochains.comm (τ i) g) u I hi
  rw [zero,Poly.zero_act,fixes_of_trivial τ triv i g] at eq
  exact eq

theorem law (τ : ι → G) (c : ι → ℤ)
    (triv : ∀ i, ∀ x : V, τ i • x = x) (outside : ∀ i ∉ J, c i = 0)
    (atI : ∀ i, ∀ j ∈ J, F.digit s (τ i) j = if i = j then (c i : ZMod p) else 0) :
    letI := X.oldAction
    Law τ X.oldVector c (fun x I => Poly.read J I x) := by
  let ax := X.oldAction
  refine ⟨crossed X.box,X.comm_fixes τ triv,?_⟩
  intro i u
  funext I
  change Poly.read J I (τ i • u - u) =
    if i ∈ I then c i • Poly.read J (I.erase i) u else 0
  by_cases hi : I ⊆ J
  · rw [map_sub]
    have e : Poly.read J I (τ i • u) =
        act 0 (F.digit s (τ i)) J.toList (fun H => Poly.read J H u) I := by
      have t := X.read_action (τ i) u I hi
      simp only [triv] at t
      exact t
    rw [e,single_act _ _ (c i : ZMod p) i _ J.nodup_toList
      (fun j hj => atI i j (mem_toList.mp hj))]
    by_cases ii : i ∈ I
    · rw [ite_eq_left (mem_toList.mpr (hi ii)),Poly.adjust_apply,ite_eq_left ii,
        ite_eq_left ii,add_sub_cancel_left,Int.cast_smul_eq_zsmul]
    · split <;> simp [Poly.adjust_apply,ii]
  · rw [Poly.read,dite_eq_right hi,AddMonoidHom.zero_apply]
    split
    · rename_i ii
      by_cases ij : i ∈ J
      · have ne : ¬I.erase i ⊆ J := fun e => hi (by
          rw [← insert_erase ii]; exact insert_subset ij e)
        rw [Poly.read,dite_eq_right ne,AddMonoidHom.zero_apply,smul_zero]
      · rw [outside i ij,zero_smul]
    · rfl

variable [Fact p.Prime] [DistribMulAction G (ZMod p)]

abbrev sheet (b : G → ZMod p) (offset : ZMod p)
    (hb : ∀ g t, d1 b g t = X.product Y B J g t) : Sheet G J B :=
  letI := X.oldAction
  letI := Y.oldAction
  { M := Poly.Coeff J V
    N := Poly.Coeff J W
    A := ZMod p
    x := X.oldVector
    y := Y.oldVector
    b := b
    B := entry X.box Y.box B J
    X := fun x I => Poly.read J I x
    Y := fun y I => Poly.read J I y
    proj := AddMonoidHom.id _
    offset := offset
    hb := hb
    prod := fun _ _ => rfl }

end Levels
end QACorner
#print axioms QACorner.single_act
#print axioms QACorner.Levels.comm_fixes
#print axioms QACorner.Levels.law
#print axioms QACorner.Levels.sheet
