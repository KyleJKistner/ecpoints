import Selmer.GeoIndex
import Selmer.GoodPlaceLocal

/-!
# A finite kernel test on divisible primary modules

Let F and D be commuting endomorphisms with finite kernels. If F is
surjective then the image of D contains ker F. Indeed, counting the
kernel of the composite in both orders gives equality. We apply this
with F a power of the uniformizer and D the Frobenius difference.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.TowerTests
open Selmer KummerPreimage Function

section Kernel
variable {Y : Type*} [AddCommGroup Y] (f g : Y →+ Y)

def kernelMap : (g.comp f).ker →+ g.ker :=
  (f.comp (g.comp f).ker.subtype).codRestrict g.ker (fun x => x.property)

def kernelEquiv : (kernelMap f g).ker ≃ f.ker where
  toFun x := ⟨x.val.val,congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property)⟩
  invFun y := ⟨⟨y.val,show g (f y.val) = 0 by rw [AddMonoidHom.mem_ker.mp y.property,
    map_zero]⟩,Subtype.ext (AddMonoidHom.mem_ker.mp y.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ker_count :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card (kernelMap f g).range :=
  (Index.card_range (kernelMap f g)).trans
    (congrArg (· * _) (Nat.card_congr (kernelEquiv f g)))

theorem ker_count_onto (onto : Surjective f) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  have h : Surjective (kernelMap f g) := by
    intro y
    obtain ⟨x,hx⟩ := onto y.val
    exact ⟨⟨x,show g (f x) = 0 by rw [hx]; exact y.property⟩,Subtype.ext hx⟩
  exact (Index.card_onto (kernelMap f g) h).trans
    (congrArg (· * _) (Nat.card_congr (kernelEquiv f g)))

theorem solve [Finite f.ker] [Finite g.ker] (onto : Surjective f)
    (comm : ∀ x, f (g x) = g (f x)) (x : Y) (hx : f x = 0) :
    ∃ y, g y = x := by
  have size : Nat.card (kernelMap g f).range = Nat.card f.ker := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := g.ker))
    rw [← ker_count,show f.comp g = g.comp f from AddMonoidHom.ext comm,ker_count_onto f g onto,
      mul_comm]
  have surj := ((Nat.bijective_iff_injective_and_card (kernelMap g f).range.subtype).mpr
    ⟨Subtype.val_injective,size⟩).2
  obtain ⟨⟨_,y,rfl⟩,e⟩ := surj ⟨x,hx⟩
  exact ⟨y.val,congrArg Subtype.val e⟩

end Kernel

section Module
open Primitive Bar FibreSubgroup

variable {J G Y : Type*} [CommRing J] [Group G] [AddCommGroup Y] [Module J Y]
  {N : G → Filter G} {π : J} {I : Subgroup G} {F : G} {H : G →* Module.End J Y}
  (primary : ∀ x : Y, ∃ n : ℕ, π^n • x = 0)
  (divide : ∀ n : ℕ, ∀ y : Y, ∃ x, π^n • x = y)
  (finite : ∀ n : ℕ, {x : Y | π^n • x = 0}.Finite)

include primary divide finite in
theorem primary_lang (L : Module.End J Y) (fix : {x : Y | L x = x}.Finite)
    (x : Y) : ∃ y, L y - y = x := by
  obtain ⟨n,hn⟩ := primary x
  let f := smulAddHom J Y (π ^ n)
  let g := L.toAddMonoidHom - AddMonoidHom.id Y
  have : Finite f.ker := (finite n).to_subtype
  have : Finite g.ker := (fix.subset (t := (g.ker : Set Y))
    (fun y hy => sub_eq_zero.mp (show L y - y = 0 from hy))).to_subtype
  exact solve f g (divide n) (fun y => (map_smul (L - 1) (π ^ n) y).symm) x hn

variable (gen : GoodPlace.Generates N I F)
  (inert : ∀ g ∈ I, ∀ x, H g x = x)
  (act : GlobalTorsion.Orbits H N)

include gen inert act in
theorem finite_fix (fix : {x : Y | ∀ g, H g x = x}.Finite) :
    {x : Y | H F x = x}.Finite := by
  apply fix.subset
  intro x hx
  let z : cycles H N := ⟨d0 H x,
    fun g => (act x g).mono (fun _ h => congrArg (· - x) h), d1_d0 H x⟩
  have eq := GoodPlace.zero_by_density gen z
    (fun i hi => sub_eq_zero.mpr (inert i hi x)) (sub_eq_zero.mpr hx)
  exact fun g => sub_eq_zero.mp (congrFun eq g)

include primary divide finite gen inert act in
theorem vanishes_iff (fix : {x : Y | ∀ g, H g x = x}.Finite) (z : cycles H N) :
    (∀ i ∈ I, z.val i = 0) ↔ (boundaries H N).mkQ z = 0 := by
  rw [← GoodPlace.unramified_iff inert]
  exact GoodPlace.unramified_zero gen inert act
    (primary_lang primary divide finite (H F) (finite_fix gen inert act fix)) _

end Module
end ECPoints.Global.TowerTests
#print axioms ECPoints.Global.TowerTests.solve
#print axioms ECPoints.Global.TowerTests.primary_lang
#print axioms ECPoints.Global.TowerTests.vanishes_iff
