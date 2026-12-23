import MRField.Ray
import OAI.NumberTheory.Transcendence.Arith.SUnitDirichlet
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Stabilization of the obstruction from global elements

For a power n there is a finite test set of places S. A principal
idele which is locally an n-th power on S and an n-th power times a
unit elsewhere passes the same test for any enlarged finite set. No
local-global principle for powers is required here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Place Idele
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def raw (T : Set (Place K)) (n : ℕ) : Subgroup (Idele K) :=
  tail T ⊔ powers (Idele K) n

theorem raw_anti : Antitone (fun T : Set (Place K) => raw T n) :=
  fun _ _ h => sup_le_sup (tail_anti h) le_rfl

def Saturated (S : Set (Place K)) (n : ℕ) : Prop :=
  ∀ T : Set (Place K), T.Finite → ∀ a : Kˣ, diag a ∈ raw S n → diag a ∈ raw T n

theorem Saturated.mono {S T : Set (Place K)} (h : Saturated S n) (hst : S ⊆ T) :
    Saturated T n := fun R hr a ha => h R hr a (raw_anti hst ha)

def test (K : Type) [Field K] [NumberField K] (s : Set Nat.Primes)
    (n : ℕ) (T : Set (Place K)) : Subgroup (SUnits K s) :=
  (raw T n).comap (Idele.diag.comp (SUnits K s).subtype)

theorem stabilize (hn : n ≠ 0) {s : Set Nat.Primes} (hs : s.Finite) :
    ∃ S : Set (Place K), S.Finite ∧
      ∀ T : Set (Place K), T.Finite → test K s n S ≤ test K s n T := by
  have : Finite (places K s) := places_finite hs
  have : Group.FG (SUnits K s) :=
    GroupFG.iff_add_fg.mpr (Module.Finite.iff_addGroup_fg.mp inferInstance)
  let U := powers (SUnits K s) n
  have : U.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hn
  let V := test K s n
  have inc (T) : U ≤ V T := by
    rintro _ ⟨x,rfl⟩
    change diag ((x : Kˣ) ^ n) ∈ raw T n
    rw [map_pow]
    exact Subgroup.mem_sup_right ⟨_,rfl⟩
  have ex : ∃ d : ℕ, ∃ S : Set (Place K), S.Finite ∧ U.index - (V S).index = d :=
    ⟨_,∅,Set.finite_empty,rfl⟩
  obtain ⟨S,hS,e⟩ := Nat.find_spec ex
  refine ⟨S,hS,fun T hT => ?_⟩
  have h₁ : V (S ∪ T) ≤ V S := Subgroup.comap_mono (raw_anti Set.subset_union_left)
  have h₂ : V (S ∪ T) ≤ V T := Subgroup.comap_mono (raw_anti Set.subset_union_right)
  have : (V (S ∪ T)).FiniteIndex := Subgroup.finiteIndex_of_le (inc _)
  have hle := Nat.find_min' ex ⟨S ∪ T,hS.union hT,rfl⟩
  have hbound := Subgroup.index_antitone (inc (S ∪ T))
  refine le_trans (show V S ≤ V (S ∪ T) from ?_) h₂
  by_contra h
  have := Subgroup.index_strictAnti (lt_of_le_not_ge h₁ h)
  omega

theorem exists_saturated (K : Type) [Field K] [NumberField K] (hn : n ≠ 0) :
    ∃ S : Set (Place K), S.Finite ∧ (∀ v, Place.inf v ∈ S) ∧ Saturated S n := by
  obtain ⟨s,hs,hc⟩ := exists_clears (K := K)
  obtain ⟨U,hU,stable⟩ := stabilize (K := K) hn hs
  let S := places K s ∪ U
  refine ⟨S,(places_finite hs).union hU,fun v => .inl (inf_mem_places v),?_⟩
  intro T hT a ha
  obtain ⟨t,ht,_,⟨x,rfl⟩,e⟩ := Subgroup.mem_sup.mp ha
  obtain ⟨y,hy,b,rfl⟩ := hc.factor x
  have eq : diag (a / b ^ n) = t * y ^ n := by
    change t * (y * diag b) ^ n = diag a at e
    rw [map_div,map_pow,← e,mul_pow,← mul_assoc,mul_div_cancel_right]
  have hunit : a / b ^ n ∈ SUnits K s := (diag_mem_restricted _ _).mp (by
    rw [eq]
    exact (restricted K s).mul_mem (tail_le_level _ _ ht) ((restricted K s).pow_mem hy n))
  have hraw : diag (a / b ^ n) ∈ raw T n := by
    apply stable T hT (show (⟨a / b ^ n,hunit⟩ : SUnits K s) ∈ test K s n U from ?_)
    change diag (a / b ^ n) ∈ raw U n
    rw [eq]
    exact (raw U n).mul_mem (Subgroup.mem_sup_left (tail_anti Set.subset_union_right ht))
      (Subgroup.mem_sup_right ⟨_,rfl⟩)
  rw [map_div,map_pow] at hraw
  have hb : (diag b) ^ n ∈ raw T n := Subgroup.mem_sup_right ⟨_,rfl⟩
  simpa only [div_mul_cancel] using (raw T n).mul_mem hraw hb

end Ray
end MRField
#print axioms MRField.Ray.exists_saturated
