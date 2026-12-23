
import MRField.Arch
import MRField.Geometry
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Nat.Totient

/-!
# Cyclic fields and their markings
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Module IntermediateField
open scoped Classical

abbrev Character (k : Type) [Field k] := CFT.Char (SAV.GK k)

def Cyclic {k : Type} [Field k] (d : ℕ) (L : Ext k) : Prop :=
  FiniteDimensional k L ∧ IsGalois k L ∧ IsCyclic Gal(L/k) ∧ finrank k L = d

namespace Character
variable {k : Type} [Field k] [NumberField k] (χ ψ : Character k)

def cut : Ext k := fixedField χ.ker

def closed : ClosedSubgroup (SAV.GK k) :=
  ⟨χ.ker,χ.ker.isClosed_of_isOpen χ.isOpen_ker⟩

theorem fixing : χ.cut.fixingSubgroup = χ.ker :=
  InfiniteGalois.fixingSubgroup_fixedField χ.closed

theorem galois : FiniteDimensional k χ.cut ∧ IsGalois k χ.cut := by
  apply (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois _).mp
  rw [fixing]
  exact ⟨χ.isOpen_ker, inferInstance⟩

theorem cyclic : IsCyclic Gal(χ.cut/k) := by
  have : χ.closed.toSubgroup.Normal := inferInstanceAs χ.ker.Normal
  have := χ.isCyclic_quotient χ.finiteIndex_ker
  let e : (SAV.GK k ⧸ χ.ker) ≃* Gal(χ.cut/k) :=
    InfiniteGalois.normalAutEquivQuotient χ.closed
  exact isCyclic_of_surjective e.toMonoidHom e.surjective

theorem degree : finrank k χ.cut = orderOf χ := by
  rw [finrank_eq_fixingSubgroup_index (AlgebraicClosure k), fixing, χ.orderOf_eq χ.finiteIndex_ker]

theorem property : Cyclic (orderOf χ) χ.cut :=
  ⟨χ.galois.1, χ.galois.2, χ.cyclic, χ.degree⟩

theorem eq : χ.cut = ψ.cut ↔ χ.ker = ψ.ker :=
  ⟨fun e => χ.fixing.symm.trans ((congrArg fixingSubgroup e).trans ψ.fixing),
   fun e => congrArg fixedField e⟩

omit [NumberField k] in
theorem contains (B : Ext k) : B ≤ χ.cut ↔ χ.ker ≤ B.fixingSubgroup :=
  IntermediateField.le_iff_le χ.ker B

theorem power : ψ.cut ≤ χ.cut ↔ ∃ i : ℕ, χ ^ i = ψ := by
  rw [χ.contains, fixing, CFT.Char.ker_le_iff_pow]

theorem exists_primitive (L : Ext k) {d : ℕ} (h : Cyclic d L) :
    ∃ χ : Character k, χ.cut = L ∧ orderOf χ = d := by
  obtain ⟨_, _, _, hd⟩ := h
  let N := Nat.card Gal(L/k)
  have : NeZero N := ⟨Nat.card_pos.ne'⟩
  let e : Gal(L/k) ≃* rootsOfUnity N qbar :=
    mulEquivOfCyclicCardEq (HasEnoughRootsOfUnity.natCard_rootsOfUnity qbar N).symm
  let j : Gal(L/k) →* qbar :=
    (Units.coeHom _).comp ((rootsOfUnity N qbar).subtype.comp e.toMonoidHom)
  have inj : Function.Injective j := by
    intro x y h
    exact e.injective (Subtype.ext (Units.ext h))
  let a : SAV.GK k →* Gal(L/k) := AlgEquiv.restrictNormalHom L
  let b := j.comp a
  have ker : b.ker = L.fixingSubgroup := by
    rw [← L.restrictNormalHom_ker]
    ext g
    change j (a g) = 1 ↔ a g = 1
    exact ⟨fun h => inj (h.trans (map_one j).symm), fun h => h ▸ map_one j⟩
  let χ : Character k := ⟨b,by rw [ker]; exact L.fixingSubgroup_isOpen⟩
  have he : χ.cut = L := by
    change fixedField b.ker = L
    rw [ker,InfiniteGalois.fixedField_fixingSubgroup]
  exact ⟨χ,he,χ.degree.symm.trans (he.symm ▸ hd)⟩

theorem card_marks :
    χ.faithfulPowers.card = Nat.totient (orderOf χ) := by
  let s := (Finset.range (orderOf χ)).filter fun x => (orderOf χ).Coprime x
  have eq : χ.faithfulPowers = s.image (χ ^ ·) := by
    ext ψ
    simp only [CFT.Char.faithfulPowers, CFT.Char.powers, s, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hk⟩
      exact ⟨i,⟨hi, ((χ.ker_pow_eq_iff i).mp hk).symm⟩,rfl⟩
    · rintro ⟨i,⟨hi,ho⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,(χ.ker_pow_eq_iff i).mpr ho.symm⟩
  rw [eq,Finset.card_image_of_injOn]
  · rfl
  · intro x hx y hy h
    exact pow_injOn_Iio_orderOf (x := χ)
      (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hy).1) h

end Character
end MRField
#print axioms MRField.Character.exists_primitive
#print axioms MRField.Character.card_marks
