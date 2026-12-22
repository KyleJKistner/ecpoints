import Bridge.PowerReplacementRationalRay
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Recovering the direction from the cyclotomic kernel

Inclusion of kernels for characters to one finite cyclic target forces
the second character to be a single nonnegative power of the first.
This includes the trivial character. It requires no finite domain.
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


theorem factor {G A : Type*} [Group G] [Group A] [Finite A] [IsCyclic A]
    (f g : G →* A) (h : f.ker ≤ g.ker) : ∃ a : ℕ, ∀ x, f x ^ a = g x := by
  have hle : g.range ≤ f.range := by
    rw [IsCyclic.subgroup_le_iff_card_dvd,← Subgroup.index_ker,← Subgroup.index_ker]
    exact Subgroup.index_dvd_of_le h
  obtain ⟨b,hb⟩ := IsCyclic.exists_generator (α := f.range)
  obtain ⟨u,hu⟩ := f.rangeRestrict_surjective b
  have hg (x : A) (hx : x ∈ f.range) : ∃ a : ℕ, f u ^ a = x := by
    obtain ⟨a,ha : b ^ a = ⟨x,hx⟩⟩ := mem_powers_iff_mem_zpowers.mpr (hb ⟨x,hx⟩)
    rw [← hu] at ha
    exact ⟨a,congrArg Subtype.val ha⟩
  obtain ⟨a,ha⟩ := hg (g u) (hle ⟨u,rfl⟩)
  refine ⟨a,fun x => ?_⟩
  obtain ⟨m,hm⟩ := hg (f x) ⟨x,rfl⟩
  have hker : u^m * x⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,hm,mul_inv_cancel]
  have e := MonoidHom.mem_ker.mp (h hker)
  rw [map_mul,map_inv,map_pow,mul_inv_eq_one,← ha,pow_right_comm,hm] at e
  exact e

variable (n : ℕ) (hk : k ≤ n) (odd : 3 ≤ p.val)
local notation "C₀" => fun u => Mode.character p (k+1) T u n (Nat.succ_le_succ hk)

include hk odd in
theorem axis_read (i : T) :
    ∃ g : BaseGal p n, ∀ u : Nat.Primes → ℕ,
      (((C₀) u g).val : QB) = zeta (N₀) ^ u i.val := by
  let z : Kummer.Labels T (N₀) := Pi.mulSingle i ((primitive_zeta (NeZero.ne (N₀))).toRootsOfUnity)
  obtain ⟨g,hg⟩ := Kummer.labels_onto p n (k+1) (Nat.succ_le_succ hk) T odd z
  refine ⟨g,fun u => ?_⟩
  rw [Mode.character_eq,Mode.value,← Finset.prod_attach]
  trans ∏ j : T, ((z j).val : QB) ^ u j.val
  · apply Finset.prod_congr rfl
    intro j _
    rw [← hg,Kummer.labels_apply]
  · rw [Finset.prod_eq_single i]
    · rw [show z i = _ from Pi.mulSingle_eq_same _ _]
      rfl
    · intro j _ hj
      rw [show z j = 1 from Pi.mulSingle_eq_of_ne hj _,Subgroup.coe_one,Units.val_one,one_pow]
    · exact fun h => False.elim (h (Finset.mem_univ _))

include hk odd in
theorem axes {u v : Nat.Primes → ℕ} (h : (C₀) u = (C₀) v) :
    encode p k T u = encode p k T v := by
  funext i
  obtain ⟨g,hg⟩ := axis_read p k T n hk odd i
  have e : zeta (N₀) ^ u i.val = zeta (N₀) ^ v i.val := by
    rw [← hg,← hg,h]
  have hp := primitive_zeta (NeZero.ne (N₀))
  rw [pow_eq_pow_mod _ hp.pow_eq_one,pow_eq_pow_mod (v i.val) hp.pow_eq_one] at e
  exact congrArg Multiplicative.ofAdd ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    (hp.pow_inj (Nat.mod_lt _ (pow_pos p.property.pos _))
      (Nat.mod_lt _ (pow_pos p.property.pos _)) e))

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.factor
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.axis_read
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.axes
