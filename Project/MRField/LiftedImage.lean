import MRField.DigitRange

/-!
# The finite piece of the comparison target

Only the image of the original classes killed at level l+1 is used.
Finiteness of the target kernel is unnecessary.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace MRField.LiftGap.Compare
open scoped Classical
variable {M U : Type} [AddCommGroup M] [AddCommGroup U]
  {D : AddMonoid.End M} {E : AddMonoid.End U} {l : ℕ} (c : Compare D E l)

def part : AddSubgroup M := (level E (l+1)).map c.into

instance finite_part [Finite E.ker] : Finite c.part := by
  have := finite_levels E (l+1)
  let f : level E (l+1) → c.part := fun x => ⟨c.into x.val,x.val,x.prop,rfl⟩
  refine Finite.of_surjective f ?_
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

theorem stable_part : ∀ x ∈ c.part, D x ∈ c.part := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨E x,?_,c.fst x⟩
  change (E ^ (l+1)) (E x) = 0
  rw [← end_mul,← pow_succ,pow_succ' E (l+1),end_mul,
    (level.mem _ _).mp hx,map_zero]

def onPart : c.part →+ c.part :=
  (D.comp c.part.subtype).codRestrict _ fun x => c.stable_part _ x.prop

theorem residue_dvd [Finite E.ker] :
    Nat.card (digits E l) ∣ Nat.card c.onPart.ker := by
  have zero : ∀ x ∈ c.part, c.back (D x) = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [c.snd,c.recover,← end_mul,← pow_succ']
    exact hx
  apply dvd_trans _ (divides_kernel c.onPart (c.back.comp c.part.subtype)
    (fun x => zero _ x.prop))
  apply AddSubgroup.card_dvd_of_le
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨c.into x,x,hx,rfl⟩,c.recover x⟩

def includeResidue : c.onPart.ker →+ D.ker :=
  (c.part.subtype.comp c.onPart.ker.subtype).codRestrict _ fun x =>
    congrArg Subtype.val (show c.onPart x.val = 0 from x.prop)

theorem injective_residue : Function.Injective c.includeResidue :=
  fun _ _ h => Subtype.ext (Subtype.ext (by have e := congrArg Subtype.val h; exact e))

end MRField.LiftGap.Compare
#print axioms MRField.LiftGap.Compare.residue_dvd
