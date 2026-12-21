import Bridge.ProcyclicSamplingField

/-!
# The kernel over the linear field is an abelian p-group

The stronger divisibility statement does not need irreducibility or
independence of the recorded classes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p


open IntermediateField

variable (z : ι → Cycle E p) (ξ : GQ →* B)

theorem joint_fixes (g : (joint E p χ).ker) :
    (L) g.val = 1 ∧ χ g.val = 1 := by
  have he := MonoidHom.mem_ker.mp g.property
  exact ⟨congrArg Units.val (congrArg Prod.fst he),congrArg Prod.snd he⟩

def overLinear : (joint E p χ).ker →* B × Multiplicative (ι → V) where
  toFun g := (ξ g.val,Multiplicative.ofAdd (values E p z g.val))
  map_one' := by
    change (ξ 1,Multiplicative.ofAdd (values E p z 1)) = 1
    rw [map_one,values_one]
    rfl
  map_mul' g h := by
    refine Prod.ext (map_mul ξ g.val h.val) (Multiplicative.toAdd.injective ?_)
    change values E p z (g.val*h.val) = values E p z g.val + values E p z h.val
    funext i
    rw [values_mul,(joint_fixes E p χ g).1,Module.End.one_apply,Pi.add_apply]

theorem overLinear_one (g : (joint E p χ).ker) :
    overLinear E p χ z ξ g = 1 ↔ Record.π E p (χ.prod ξ) z g.val = 1 := by
  change (ξ g.val,Multiplicative.ofAdd (values E p z g.val)) =
    (1,Multiplicative.ofAdd 0) ↔ _
  rw [Prod.mk.injEq,EmbeddingLike.apply_eq_iff_eq,recording_trivial,MonoidHom.prod_apply,
    Prod.ext_iff,(joint_fixes E p χ g).1,(joint_fixes E p χ g).2]
  simp only [Prod.fst_one,Prod.snd_one,true_and,funext_iff]
  rfl

variable (hχ : IsLocallyConstant χ) (hξ : IsLocallyConstant ξ)

theorem linear_le (hχ : IsLocallyConstant χ) :
    cut (joint E p χ) ≤ exposure E p χ z ξ := by
  apply (IntermediateField.le_iff_le (Record.π E p (χ.prod ξ) z).ker _).mpr
  rw [cut_fixing _ (joint_lc E p χ hχ)]
  intro g hg
  have h := (recording_trivial E p (χ.prod ξ) z g).mp (MonoidHom.mem_ker.mp hg)
  exact MonoidHom.mem_ker.mpr (Prod.ext (Units.ext h.1) (congrArg Prod.fst h.2.1))

variable [Fintype ι]
include hχ hξ

theorem overLinear_aut :
    let _ := (inclusion (linear_le E p χ z ξ hχ)).toAlgebra
    ∃ e : (overLinear E p χ z ξ).range ≃* Gal((exposure E p χ z ξ)/(cut (joint E p χ))),
      ∀ (g : (joint E p χ).ker) (x : exposure E p χ z ξ),
        (e ((overLinear E p χ z ξ).rangeRestrict g) x).val = g.val x.val := by
  have hl : IsLocallyConstant (χ.prod ξ) := hχ.prodMk hξ
  let _ := (galois E p (χ.prod ξ) z hl).2
  apply relative_aut _ _ (joint_lc E p χ hχ) (linear_le E p χ z ξ hχ)
  intro g
  rw [exposure,fieldOf,cut_fixing _ (recording_lc _ _ _ _ hl), MonoidHom.mem_ker]
  exact overLinear_one E p χ z ξ g

theorem overLinear_card :
    relativeFinrank (linear_le E p χ z ξ hχ) = Nat.card (overLinear E p χ z ξ).range := by
  let _ := (inclusion (linear_le E p χ z ξ hχ)).toAlgebra
  obtain ⟨_,_⟩ := galois_over E p (χ.prod ξ) z (hχ.prodMk hξ) (linear_le E p χ z ξ hχ)
  obtain ⟨e,_⟩ := overLinear_aut E p χ z ξ hχ hξ
  rw [relativeFinrank,← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr e.toEquiv).symm

theorem overLinear_dvd :
    relativeFinrank (linear_le E p χ z ξ hχ) ∣ Nat.card B * p.val ^ (2 * Fintype.card ι) := by
  rw [overLinear_card E p χ z ξ hχ hξ]
  have h := (overLinear E p χ z ξ).range.card_subgroup_dvd_card
  rw [Nat.card_prod,Nat.card_congr (Multiplicative.toAdd (α := ι → V)),tuple_card] at h
  exact h

theorem overLinear_power (a : ℕ) (ha : Nat.card B = p.val ^ a) :
    ∃ i ≤ a + 2 * Fintype.card ι, relativeFinrank (linear_le E p χ z ξ hχ) = p.val ^ i := by
  apply (Nat.dvd_prime_pow p.property).mp
  rw [pow_add,← ha]
  exact overLinear_dvd E p χ z ξ hχ hξ

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.overLinear_aut
#print axioms ECPoints.Curve.Sampling.overLinear_card
#print axioms ECPoints.Curve.Sampling.overLinear_dvd
#print axioms ECPoints.Curve.Sampling.overLinear_power
