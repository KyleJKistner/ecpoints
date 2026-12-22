import Bridge.PowerCellActual
import Bridge.HaarFiniteGoodSample

/-!
# The silent interval pool is a function of the recorded data
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Exclusion.Pair.Sites
open Filter Finset
open scoped Topology Classical



open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 180000

variable {G : Type} [CommGroup G] [Fintype G]
  {T : PrimeSet} {X : ℝ} {p : Nat.Primes} {k n : ℕ}

abbrev Snapshot (G : Type) [CommGroup G] [Fintype G] (p : Nat.Primes) (k n : ℕ)
    (T : PrimeSet) := Σ B, Archive G p k n T B

def domain (r : Snapshot G p k n T) : Finset ℕ := r.2.2.2.2.1

def saved (r : Snapshot G p k n T) (i : ℕ) :
    Option (Entry G p k r.1) := r.2.2.2.2.2.2 i

/-- All occupied intervals of a prescribed subgroup and width zero,
including intervals held fixed by the current mask. -/
def bands (C : Subgroup G) (r : Snapshot G p k n T) : Finset ℕ :=
  (domain r).filter fun i => ∃ e, saved r i = some e ∧ e.1 = C ∧ e.2.1 = 0

theorem bands_subset (C : Subgroup G) (r : Snapshot G p k n T) :
    bands C r ⊆ domain r := Finset.filter_subset _ _

theorem bands_disjoint (r : Snapshot G p k n T) {C D : Subgroup G} (hne : C ≠ D) :
    Disjoint (bands C r) (bands D r) := by
  apply Finset.disjoint_left.mpr
  intro i hc hd
  obtain ⟨e,he,he',_⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨f,hf,hf',_⟩ := (Finset.mem_filter.mp hd).2
  have eq : e = f := Option.some.inj (he.symm.trans hf)
  exact hne (he'.symm.trans ((congrArg Prod.fst eq).trans hf'))


variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a b : ↥(MarkedSpace G X)) (C : Subgroup G)
local notation "r₀" => record E p k ℓ move T hp hG a
local notation "r₁" => record E p k ℓ move T hp hG b
local notation "x₀" => reduced T (markedCoordinates p hp hG a)
local notation "x₁" => reduced T (markedCoordinates p hp hG b)
local notation "I₀" => occupied X (x₀)
local notation "I₁" => occupied X (x₁)
local notation "B₀" => bands C (r₀)
local notation "B₁" => bands C (r₁)

theorem domain_record : domain (r₀) = I₀ := rfl

theorem saved_record (i : ↥(I₀)) :
    saved (r₀) i.val = some (code E p k ℓ (retained E p (x₀)) move i.val
      (occupant X (x₀) i) (Split.value (x₀) (occupant X (x₀) i))) := by
  simp only [saved,record,tag,key,recordData,dite_eq_left i.property,entry]

theorem mem_bands (i : ↥(I₀)) :
    i.val ∈ (B₀) ↔ PivotSite E p C X (x₀) i := by
  rw [bands,Finset.mem_filter,and_iff_right (show i.val ∈ domain (r₀) from i.property),
    saved_record E p k ℓ move T hp hG a i]
  constructor
  · rintro ⟨e,he,hc,hw⟩
    have he' := Option.some.inj he
    subst e
    exact ⟨hw,hc⟩
  intro h
  exact ⟨_,rfl,h.2,h.1⟩

theorem bands_iff (i : ℕ) :
    i ∈ (B₀) ↔ ∃ h : i ∈ (I₀), PivotSite E p C X (x₀) ⟨i,h⟩ := by
  refine ⟨fun hi => ⟨bands_subset C (r₀) hi,?_⟩,?_⟩
  · exact (mem_bands E p k ℓ move T hp hG a C ⟨i,bands_subset C (r₀) hi⟩).mp hi
  rintro ⟨h,hpiv⟩
  exact (mem_bands E p k ℓ move T hp hG a C ⟨i,h⟩).mpr hpiv

theorem mask_independent (other : ℕ → Prop) :
    (B₀) = bands C (record E p k ℓ other T hp hG a) := by
  ext j
  rw [bands_iff,bands_iff]

end ECPoints.Exclusion.Pair.Sites

#print axioms ECPoints.Exclusion.Pair.Sites.bands_subset
#print axioms ECPoints.Exclusion.Pair.Sites.bands_disjoint
#print axioms ECPoints.Exclusion.Pair.Sites.saved_record
#print axioms ECPoints.Exclusion.Pair.Sites.mem_bands
#print axioms ECPoints.Exclusion.Pair.Sites.bands_iff
#print axioms ECPoints.Exclusion.Pair.Sites.mask_independent
