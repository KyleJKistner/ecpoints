import Selmer.AwayTwist

/-!
# One local subgroup suffices for every twist

Choose a uniquely p-divisible lattice over the common splitting field of
the switches. It suffices that the original action and the isogeny preserve
this lattice. Taking twisted fixed points gives a finite-index p-divisible
subgroup in each local point group.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.Away
open SwitchRing

variable {A D ι : Type*} [AddCommGroup A] [Group D]
  {p : ℕ} [NeZero p] [Fintype ι] {φ : AddMonoid.End A}
  (root : (φ + 1) ^ p = 1) (e : ι → Fin p)
  (ν : D →* Switches ι p) (M : D →* AddMonoid.End A)
  (comm : ∀ g a, φ (M g a) = M g (φ a))

def splitPoints : AddSubgroup A := rational (M.comp ν.ker.subtype)

structure Common (φ : AddMonoid.End A) where
  U : AddSubgroup A
  finite : (Set.range fun x : splitPoints ν M => (QuotientAddGroup.mk' U) x.val).Finite
  action : ∀ g x, x ∈ U → M g x ∈ U
  stable : ∀ x, x ∈ U → φ x ∈ U
  divide : ∀ x ∈ U, ∃! y : A, y ∈ U ∧ p • y = x

variable (C : Common ν M φ)

theorem Common.switched (g : D) (x : A) (hx : x ∈ C.U) :
    twist root e ν M comm g x ∈ C.U := by
  have aux : ∀ n : ℕ, ((φ+1)^n) (M g x) ∈ C.U := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact C.action g _ hx
    | succ n ih =>
      rw [pow_succ']
      exact C.U.add_mem (C.stable _ ih) ih
  exact aux _

theorem split_of_twist (x : A) (hx : x ∈ rational (twist root e ν M comm)) :
    x ∈ splitPoints ν M := by
  intro g
  have eq := hx g.val
  rw [twist_ker root e ν M comm g.val g.property] at eq
  exact eq

include C in
theorem Common.lattice : Lattice (rational (twist root e ν M comm)) p := by
  let H := rational (twist root e ν M comm)
  let f := (QuotientAddGroup.mk' C.U).comp H.subtype
  have fin : Finite f.range := by
    apply Set.Finite.to_subtype
    apply C.finite.subset
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,split_of_twist root e ν M comm _ x.property⟩,rfl⟩
  refine ⟨f.ker,Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange f).injective,?_⟩
  have mem (x : H) : x ∈ f.ker ↔ x.val ∈ C.U := QuotientAddGroup.eq_zero_iff _
  intro x hx
  obtain ⟨y,⟨hy,eq⟩,unique⟩ := C.divide _ ((mem x).mp hx)
  have rat : y ∈ H := by
    intro g
    refine unique _ ⟨C.switched root e ν M comm g _ hy,?_⟩
    rw [← map_nsmul,eq]
    exact x.property g
  exact ⟨⟨y,rat⟩,(mem _).mpr hy,Subtype.ext eq⟩

end Selmer.KummerPreimage.Away

#print axioms Selmer.KummerPreimage.Away.Common.lattice
