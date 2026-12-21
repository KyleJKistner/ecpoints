import Bridge.UnitHom

/-!
# The torsion term is the Tate line

Identify the p-torsion in the local multiplicative group by an
equivariant coordinate on the p-th roots of unity.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints.Local.Classes
open OAI.NumberTheory.Transcendence Arith LocalCoh Arith.Local
open Function IntermediateField Representation Module
open ECPoints.Lattice

variable {p : ℕ} [Fact p.Prime]
  (N : Subgroup (GQp p)) (op : IsOpen (N : Set (GQp p)))
  (tr : N ≤ (tate p).ker)
local notation "k" => ZMod p
local notation "G" => GQp p
local notation "A" => Additive (fixedField N)ˣ
local notation "T" => AddSubgroup.torsionBy (Additive (fixedField N)ˣ) (p : ℤ)

theorem exists_coord (x : T) : ∃ a : k, Base.root p p a = inc N x.val.toMul := by
  have h : x.val.toMul^p = 1 :=
    congrArg Additive.toMul (AddSubgroup.torsionBy.nsmul_iff.mp x.property)
  exact Base.exists_root p p (by rw [← map_pow,h,map_one])

def coord : T →+ k :=
  AddMonoidHom.mk' (fun x => (exists_coord N x).choose) (by
    intro x y
    apply Base.inj_root p p
    rw [AddChar.map_add_eq_mul,(exists_coord N _).choose_spec,
      (exists_coord N _).choose_spec,(exists_coord N _).choose_spec]
    exact map_mul (inc N) _ _)

theorem coord_spec (x : T) : Base.root p p (coord N x) = inc N x.val.toMul :=
  (exists_coord N x).choose_spec

theorem coord_injective : Injective (coord N) := by
  intro x y h
  apply Subtype.ext
  apply Additive.toMul.injective
  apply inc_inj N
  rw [← coord_spec,← coord_spec,h]

include tr in
theorem coord_onto : Surjective (coord N) := by
  intro a
  obtain ⟨x,hx⟩ := roots N tr _ (Base.root_pow p p a)
  have h : Additive.ofMul x ∈ T := by
    refine AddSubgroup.torsionBy.nsmul_iff.mpr (Additive.toMul.injective (inc_inj N ?_))
    change inc N (x^p) = inc N 1
    rw [map_pow,hx,Base.root_pow,map_one]
  refine ⟨⟨Additive.ofMul x,h⟩,Base.inj_root p p ?_⟩
  rw [coord_spec]
  exact hx

theorem finite_torsion : Finite T := Finite.of_injective _ (coord_injective N)

theorem coord_kernel (x : T) : coord N x = 0 ↔ ∃ y : T, p • y = x := by
  constructor
  · intro h
    exact ⟨0,by rw [smul_zero]; exact coord_injective N (by rw [h,map_zero])⟩
  · rintro ⟨y,rfl⟩
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul k,ZMod.natCast_self,zero_smul]

variable [N.Normal]

theorem coord_act (h : G ⧸ N) (x : T) :
    coord N ((onTorsion (Lattice.unitHom N op) p h).toAdd x) =
      QuotientGroup.lift N (tate p) tr h (coord N x) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N h
  apply Base.inj_root p p
  rw [coord_spec,onTorsion_apply,unit_mk,← coord_spec,(whole p).act_root]
  rfl

theorem torsion_count {W : Type} [AddCommGroup W] [Module k W] (ρ : Representation k (G ⧸ N) W) :
    Nat.card (IntertwiningMap (QuotientGroup.lift N (tate p) tr) ρ) =
      Nat.card (EH (onTorsion (Lattice.unitHom N op) p) ρ) :=
  Nat.card_congr (Equiv.ofBijective _ (descend_bij (coord N) (coord_onto N tr)
    (coord_kernel N) _ _ ρ (coord_act N op tr)))

end ECPoints.Local.Classes
#print axioms ECPoints.Local.Classes.torsion_count
