import MRField.Release.ScoutResidualSum

/-!
# Localization, constants and all local dual tests in one row

Each place has its own linear subspace of allowed cochains. The row
annihilator gives every local orthogonality condition separately.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Cyclic
open Selmer Selmer.Primitive Selmer.Bar Selmer.ScalarRealization Filter Topology Function Module
open scoped Classical

variable {B : IntermediateField ℚ ℂ} [NumberField B] {p : ℕ} [Fact p.Prime]
    {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "k" => ZMod p
local notation "D" => Dual k H
local notation "χ₀" => tateLine B p
local notation "id₀" => MonoidHom.id (GK B)

variable (odd : 2 < p) {J : Finset Point}
    (C : ∀ v : J, Submodule (ZMod p) (localGal B v.val.2 → H))
    (P : Submodule (ZMod p) (GK B → H))
    (W : Submodule (ZMod p) (GK B → Dual (ZMod p) H))
    (useP : ∀ x ∈ P, ∀ v : J, localize v.val x ∈ C v)
    (boundaries : ∀ v : J, ∀ t : H, cob a v.val t ∈ C v)
abbrev Row := (v : J) → C v
local notation "R" => Row C

def locations : P →ₗ[k] R where
  toFun x v := ⟨localize v.val x.val,useP x.val x.property v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def constants : (J → H) →ₗ[k] R where
  toFun t v := ⟨cob a v.val (t v),boundaries v _⟩
  map_add' r s := by
    funext v
    apply Subtype.ext
    funext g
    change cob a v.val (r v + s v) g = cob a v.val (r v) g + cob a v.val (s v) g
    rw [cob,cob,cob,map_add]
    abel
  map_smul' c r := by
    funext v
    apply Subtype.ext
    funext g
    change cob a v.val (c • r v) g = c • cob a v.val (r v) g
    rw [cob,cob,map_smul,smul_sub]

def testsAt : W →ₗ[k] Dual k R where
  toFun y :=
    { toFun := fun l => ∑ v : J, localPairing v.val odd y.val (l v).val
      map_add' := fun l t => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => map_add _ _ _
      map_smul' := fun c l => by
        rw [RingHom.id_apply,Finset.smul_sum]
        exact Finset.sum_congr rfl fun v _ => map_smul _ _ _ }
  map_add' y z := by
    apply LinearMap.ext
    intro l
    change ∑ v : J, localPairing v.val odd (y.val + z.val) (l v).val =
      (∑ v : J, localPairing v.val odd y.val (l v).val) +
      ∑ v : J, localPairing v.val odd z.val (l v).val
    simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' c y := by
    apply LinearMap.ext
    intro l
    change ∑ v : J, localPairing v.val odd (c • y.val) (l v).val =
      c • ∑ v : J, localPairing v.val odd y.val (l v).val
    simp only [map_smul,LinearMap.smul_apply,Finset.smul_sum]

theorem at_one (y : W) (hy : y ∈ LinearMap.ker (testsAt odd C W))
    (v : J) (f : C v) : localPairing v.val odd y.val f.val = 0 := by
  let l : R := Pi.single v f
  have e : ∑ i : J, localPairing i.val odd y.val (l i).val = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hy) l
  rw [Finset.sum_eq_single v] at e
  · simpa only [l,Pi.single_eq_same] using e
  · intro t _ ne
    simp only [l,Pi.single_eq_of_ne ne,Submodule.coe_zero,map_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

end MRScout.Residual
#print axioms MRScout.Residual.Row
#print axioms MRScout.Residual.locations
#print axioms MRScout.Residual.constants
#print axioms MRScout.Residual.testsAt
#print axioms MRScout.Residual.at_one
