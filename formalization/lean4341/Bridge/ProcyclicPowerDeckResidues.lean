import Bridge.ProcyclicPowerResidues
import Bridge.ProcyclicPowerSigns

/-!
# Geometric deck action in the residue labels of the statement

After transporting coordinates into the exact residue-indexed trace
subgroup, postcomposition by the deck isomorphism reads the next entry.
Its inverse reads the previous one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7300

namespace ECPoints.Global.RelativeVariety.Residues
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve CategoryTheory
open scoped Fin.CommRing Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  {α : Additive GQ →+ Fin (p.val ^ (k+1))} (D : Model E p k α)
local notation "F" => Fin (p.val ^ (k+1))
local notation "Z" => ZMod (p.val ^ (k+1))
local notation "P" => SAV.AbVar.Point (variety E) (AlgebraicClosure ℚ)
local notation "A" => SAV.AbVar.Point (Model.variety D) (AlgebraicClosure ℚ)
local notation "e₀" => Curve.points E (AlgebraicClosure ℚ)

def turn : (A) ≃+ (A) where
  toFun := CyclotomicVariety.Push.point D.variety D.variety D.deck.hom (AlgebraicClosure ℚ)
  invFun := CyclotomicVariety.Push.point D.variety D.variety D.deck.inv (AlgebraicClosure ℚ)
  left_inv x := by
    change (Additive.toMul x ≫ D.deck.hom) ≫ D.deck.inv = Additive.toMul x
    rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  right_inv x := by
    change (Additive.toMul x ≫ D.deck.inv) ≫ D.deck.hom = Additive.toMul x
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  map_add' := map_add _

theorem turn_label (x : A) (i : Z) : label D (turn D x) i = label D x (i+1) := by
  obtain ⟨j,rfl⟩ := (coord p k).surjective i
  have e : coord p k j + 1 = coord p k (j+1) := by rw [map_add,map_one]
  apply (e₀).injective
  rw [e,label_at,label_at]
  exact D.points_deck (RingHom.id QB) x j

theorem inverse_label (x : A) (i : Z) :
    label D ((turn D).symm x) i = label D x (i-1) := by
  have h := turn_label D ((turn D).symm x) (i-1)
  rw [AddEquiv.apply_symm_apply,sub_add_cancel] at h
  exact h.symm


def deckPerm : Equiv.Perm (A) := (turn D).toEquiv

theorem turn_pow_label (m : ℕ) (x : A) (i : Z) :
    label D ((deckPerm D ^ m) x) i = label D x (i + m) := by
  induction m generalizing i with
  | zero => rw [pow_zero,Nat.cast_zero,add_zero]; rfl
  | succ m ih =>
    rw [pow_succ' (deckPerm D) m]
    change label D (turn D ((deckPerm D ^ m) x)) i = _
    rw [turn_label,ih,Nat.cast_succ,add_assoc,add_comm 1]

variable (H : AddSubgroup (ZMod (p.val ^ (k+1)) → (variety E).Point (AlgebraicClosure ℚ)))
  (hH : ∀ f, f ∈ H ↔ traceCondition p k E f)

theorem geom_rotation (x : A) (i : Z) :
    (geom D H hH (turn D x)).val i = (geom D H hH x).val (i+1) :=
  turn_label D x i

theorem geom_inverse (x : A) (i : Z) :
    (geom D H hH ((turn D).symm x)).val i = (geom D H hH x).val (i-1) :=
  inverse_label D x i

theorem geom_iterate (m : ℕ) (x : A) (i : Z) :
    (geom D H hH ((deckPerm D ^ m) x)).val i = (geom D H hH x).val (i+m) :=
  turn_pow_label D m x i

end ECPoints.Global.RelativeVariety.Residues

#print axioms ECPoints.Global.RelativeVariety.Residues.geom_rotation
#print axioms ECPoints.Global.RelativeVariety.Residues.geom_inverse
#print axioms ECPoints.Global.RelativeVariety.Residues.geom_iterate
