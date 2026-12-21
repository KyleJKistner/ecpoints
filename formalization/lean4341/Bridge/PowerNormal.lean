import Bridge.PowerBlocks

/-!
# Restriction of an ambient integral lattice to primitive tuples

The normal lattice theorem already commutes with rotation. A sum of
rotations detects the higher-order relative norm, so its kernel cuts
out the primitive lattice integrally, before any division by p.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5100
namespace ECPoints.RelativeTwist
open Selmer KummerPreimage ECPoints.PadicChart
open scoped Fin.CommRing Classical
variable {p q N : ℕ} [NeZero N] [NeZero q] (h : N = q*p)
local notation "B" => kernel h
local notation "T" => Selmer.SwitchRing.Frame.Arithmetic.Tuples

namespace Normal

open Function Selmer.SwitchRing.Frame.Arithmetic

theorem pull {X Y V W : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup V] [AddCommGroup W] (i : X →+ Y) (j : V →+ Y) (k : W →+ V)
    (hi : Injective i) (hj : Injective j) (hk : Injective k) (fin : j.range.FiniteIndex)
    (eq : ∀ x, j x ∈ i.range ↔ x ∈ k.range) :
    ∃ L : AddSubgroup X, L.FiniteIndex ∧ Nonempty (L ≃+ W) := by
  let L := j.range.comap i
  have he : (i.comp L.subtype).range = (j.comp k).range := by
    apply AddSubgroup.ext
    intro y
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨w,hw⟩ := show i x ∈ j.range from hx
      obtain ⟨v,rfl⟩ := (eq w).mp (hw.symm ▸ (show i x ∈ i.range from ⟨x,rfl⟩))
      exact ⟨v,hw⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨w,hw⟩ := (eq (k x)).mpr ⟨x,rfl⟩
      exact ⟨⟨w,show i w ∈ j.range from ⟨k x,hw.symm⟩⟩,hw⟩
  have inj : Injective (i.comp L.subtype) := hi.comp Subtype.val_injective
  have inj' : Injective (j.comp k) := hj.comp hk
  exact ⟨L,inferInstance,⟨((AddMonoidHom.ofInjective inj).trans
    (AddEquiv.addSubgroupCongr he)).trans (AddMonoidHom.ofInjective inj').symm⟩⟩

variable {A Z : Type} [AddCommGroup A] [AddCommGroup Z]

def norm (x : (T) N A) : (T) N A :=
  ∑ b : B, (rotate N A ^ b.val.val) x

theorem norm_val (x : (T) N A) (i : Fin N) : (norm h x).val i = trace (B) x.val i := by
  let f : (T) N A →+ A := AddMonoidHom.mk' (fun y => y.val i) (fun _ _ => rfl)
  change f (∑ b : B, (rotate N A ^ b.val.val) x) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change ((rotate N A ^ b.val.val) x).val i = _
  rw [rotate_pow_apply,Fin.cast_val_eq_self]


theorem norm_zero (x : (T) N A) :
    norm h x = 0 ↔ x.val ∈ normZero (B) A := by
  change norm h x = 0 ↔ ∀ i, trace (B) x.val i = 0
  simp only [← norm_val]
  exact ⟨fun H => by rw [H]; intro i; rfl,fun H => Subtype.ext (funext H)⟩

variable (j : (T) N Z →+ (T) N A) (inj : Injective j)
    (law : ∀ x, j (rotate N Z x) = rotate N A (j x))

include law in
theorem norm_map (x : (T) N Z) : norm h (j x) = j (norm h x) := by
  rw [norm,norm,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  generalize b.val.val = n
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change rotate N A ((rotate N A ^ n) (j x)) = j (rotate N Z ((rotate N Z ^ n) x))
    rw [ih,law]

include inj law in
theorem norm_iff (x : (T) N Z) : (j x).val ∈ normZero (B) A ↔ x.val ∈ normZero (B) Z := by
  rw [← norm_zero,← norm_zero,norm_map h j law,map_eq_zero_iff j inj]

end Normal
end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.Normal.pull
#print axioms ECPoints.RelativeTwist.Normal.norm_iff
