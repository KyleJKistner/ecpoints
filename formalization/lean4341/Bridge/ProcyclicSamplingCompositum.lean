import Bridge.ProcyclicSamplingField

/-!
# The actual compositum with all of the radical fields

We identify the unconditioned ambient finite group. Its degree
can grow with the number of coordinates. This is distinct from the
degree bound for a single Fourier mode.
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


open IntermediateField Record.Kummer

variable (n : ℕ) (z : ι → Cycle E p) (ξ : GQ →* B) (k : ℕ) (hk : k ≤ n+1)
    (T : Finset Nat.Primes)

abbrev sides := withLabels p n (ξ.comp (BaseGal p n).subtype) k hk T
abbrev combined := exposure E p (level p n) z ξ ⊔ radicals p n k T

theorem combined_le : cut (level p n) ≤ combined E p n z ξ k T :=
  (exposure_le E p _ z ξ (level_lc p n)).trans le_sup_left

theorem sides_one (g : (level p n).ker) :
    record E p (level p n) z (sides p n ξ k hk T) g = 1 ↔
      record E p (level p n) z (side (level p n) ξ) g = 1 ∧
      g.val ∈ (radicals p n k T).fixingSubgroup := by
  have he : labels p n k hk T (toBase p n g) = 1 ↔
      g.val ∈ (radicals p n k T).fixingSubgroup := by
    rw [← MonoidHom.mem_ker,labels_ker]
    rfl
  change (Record.π E p (level p n) z g.val,ξ g.val,labels p n k hk T (toBase p n g)) =
    (1,1,1) ↔ (Record.π E p (level p n) z g.val,ξ g.val) = (1,1) ∧ _
  rw [Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq,he,and_assoc]

variable [Fintype ι] (hξ : IsLocallyConstant ξ)

include hξ hk in
theorem combined_galois : IsGalois ℚ (combined E p n z ξ k T) := by
  let _ := (galois E p ((level p n).prod ξ) z ((level_lc p n).prodMk hξ)).2
  let _ := radicals_galois p n k T hk
  exact inferInstanceAs (IsGalois ℚ
    (fieldOf E p ((level p n).prod ξ) z ⊔ radicals p n k T : IntermediateField ℚ QB))

include hξ in
theorem combined_finite : FiniteDimensional ℚ (combined E p n z ξ k T) := by
  let _ := (galois E p ((level p n).prod ξ) z ((level_lc p n).prodMk hξ)).1
  let _ := radicals_finite p n k T
  exact IntermediateField.finiteDimensional_sup _ _

include hξ in
theorem combined_aut :
    let _ := (inclusion (combined_le E p n z ξ k T)).toAlgebra
    ∃ e : Recorded E p (level p n) z (sides p n ξ k hk T) ≃*
      Gal((combined E p n z ξ k T)/(cut (level p n))),
      ∀ (g : (level p n).ker) (x : combined E p n z ξ k T),
        (e (qmap E p (level p n) z (sides p n ξ k hk T) g) x).val = g.val x.val := by
  let _ := combined_galois E p n z ξ k hk T hξ
  apply relative_aut _ _ (level_lc p n) (combined_le E p n z ξ k T)
  intro g
  have hl : IsLocallyConstant ((level p n).prod ξ) := (level_lc p n).prodMk hξ
  rw [combined,fixingSubgroup_sup,Subgroup.mem_inf,exposure,fieldOf,
    cut_fixing _ (recording_lc _ _ _ _ hl),MonoidHom.mem_ker,sides_one,record_one]

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.sides_one
#print axioms ECPoints.Curve.Sampling.combined_galois
#print axioms ECPoints.Curve.Sampling.combined_finite
#print axioms ECPoints.Curve.Sampling.combined_aut
