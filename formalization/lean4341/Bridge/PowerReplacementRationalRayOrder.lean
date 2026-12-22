import Bridge.PowerReplacementRationalRayGroup

/-!
# Exact order of the cyclotomic radical fields

The cyclic subgroups indexing the modes correspond, with inclusions,
to the radical fields over the cyclotomic base. Hence different
directions really give different fields there. Enlarging that base
may identify directions, as can extra event conditions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

open ECPoints.Curve.Record

variable (p : Nat.Primes) (k : ℕ) (T : PrimeSet)
local notation "N₀" => p.val ^ (k+1)
local notation "R₀" => Reading p (k+1) T

variable (n : ℕ) (hk : k ≤ n) (odd : 3 ≤ p.val)
local notation "C₀" => fun u => Mode.character p (k+1) T u n (Nat.succ_le_succ hk)
local notation "F₀" => cut (ECPoints.Curve.Record.level p n)
local notation "J₀" => fun u => Mode.field p (k+1) T u (F₀)


include hk odd in
theorem kernel_order (u v : Nat.Primes → ℕ) :
    ((C₀) u).ker ≤ ((C₀) v).ker ↔ (index p k T v).val ≤ (index p k T u).val := by
  change _ ↔ Subgroup.zpowers (encode p k T v) ≤ Subgroup.zpowers (encode p k T u)
  rw [Subgroup.zpowers_le,← mem_powers_iff_mem_zpowers]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := factor _ _ h
    have e : (C₀) (scaleMode a u) = (C₀) v := by
      exact (scale_character p k n T hk u a).trans (MonoidHom.ext ha)
    exact ⟨a,(encode_pow p k T a u).symm.trans (axes p k T n hk odd e)⟩
  · rintro ⟨a,ha : encode p k T u ^ a = encode p k T v⟩ g hg
    rw [MonoidHom.mem_ker,Subtype.ext_iff,Units.ext_iff,Mode.character_eq,Subgroup.coe_one,
      Units.val_one] at hg ⊢
    rw [← same_value ((encode_pow _ _ _ _ _).trans ha),scale_value,hg,one_pow]

theorem char_kernel (u : Nat.Primes → ℕ) (g : BaseGal p n) :
    g ∈ ((C₀) u).ker ↔ g.val ∈ ((J₀) u).fixingSubgroup := by
  change _ ↔ g.val ∈ (Mode.field p (k+1) T u (F₀)).fixingSubgroup
  rw [MonoidHom.mem_ker,Subtype.ext_iff,Units.ext_iff,Mode.character_eq,Subgroup.coe_one,
    Units.val_one,Mode.value_eq,div_eq_one_iff_eq (Mode.radical_ne p _ _ _),
    Mode.field,fixing_root,and_iff_right g.property]

include hk odd in
theorem field_order (u v : Nat.Primes → ℕ) :
    (J₀) v ≤ (J₀) u ↔ (index p k T v).val ≤ (index p k T u).val := by
  rw [← kernel_order p k T n hk odd u v]
  constructor
  · intro h g hg
    exact (char_kernel p k T n hk v g).mpr
      (((J₀) v).fixingSubgroup_le h ((char_kernel p k T n hk u g).mp hg))
  · intro h
    rw [← InfiniteGalois.fixedField_fixingSubgroup ((J₀) u),IntermediateField.le_iff_le]
    intro g hg
    let a : BaseGal p n := ⟨g,(F₀).fixingSubgroup_le (Mode.le_field _ _ _ _ _) hg⟩
    exact (char_kernel p k T n hk v a).mp (h ((char_kernel p k T n hk u a).mpr hg))

def field (c : Directions p k T) := (J₀) (exps p k T c)

include hk odd in
theorem injective : Function.Injective (field p k T n) := by
  intro c d h
  apply Subtype.ext
  have e := (field_order p k T n hk odd (exps p k T d) (exps p k T c)).mp h.le
  have e' := (field_order p k T n hk odd (exps p k T c) (exps p k T d)).mp h.ge
  rw [index_exps,index_exps] at e e'
  exact le_antisymm e e'

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.kernel_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.char_kernel
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.field_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.injective
