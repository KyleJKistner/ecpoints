import Bridge.ProcyclicTiltCover
import Bridge.HaarFiniteInertiaRead

/-!
# Exterior rank for each actual marked field

Only active exterior sites outside the exceptional set require labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

open ECPoints.Conductor ECPoints.Statement ECPoints.Global.NorthBridge
open ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North Module
attribute [local instance] isGalois_fixedField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet) (T : Set Nat.Primes)
   (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) (φ : MarkedExt G)

abbrev inertiaType (φ : MarkedExt G) (q : Nat.Primes) : Subgroup G :=
  Marked.inertiaImage (galEquiv φ) q

include hG in
theorem live_type {q : Nat.Primes} (h : q ∈ MarkedData.active E p (π.comp φ.val)) :
    inertiaType φ q ∈ Margin.active π := by
  have ne : q ≠ p := fun eq => h.1 (.inl eq)
  have nz : (inertiaType φ q).map π ≠ ⊥ := by
    obtain ⟨i,hi,hg⟩ := h.2.1
    refine fun e => hg (Subgroup.mem_bot.mp ?_)
    rw [← e,inertiaType,marked_inertiaImage_eq,Subgroup.map_map]
    exact ⟨i,hi,rfl⟩
  refine (Margin.mem_active π).mpr ⟨?_,nz⟩
  rw [inertiaType,marked_inertiaImage_eq,inertia_eq_zpowers_read p q ne hG _ (marked_lc φ)]
  apply zpowers_mem_cyclicSubgroups
  intro h0
  rw [inertiaType,marked_inertiaImage_eq,inertia_eq_zpowers_read p q ne hG _ (marked_lc φ),
    h0,Subgroup.zpowers_one_eq_bot,Subgroup.map_bot] at nz
  exact nz rfl

def exterior (hp : 3 ≤ p.val) : PrimeSet :=
  (active_finite E p d (π.comp φ.val) ((marked_lc φ).comp π) hp).toFinset.filter
    fun q => q ∉ T ∧ q ∉ S

local notation "I₀" => exterior p d π E S T φ hp

theorem mem_exterior {q : Nat.Primes} :
    q ∈ (I₀) ↔ q ∈ MarkedData.active E p (π.comp φ.val) ∧ q ∉ T ∧ q ∉ S := by
  rw [exterior,mem_filter,Set.Finite.mem_toFinset]

include hG in
theorem exterior_active (q : ↥(I₀)) : inertiaType φ q.val ∈ Margin.active π :=
  live_type p d π E hG φ ((mem_exterior p d π E S T hp φ).mp q.property).1

variable {L : Type} (e : L ≃ (↥(exterior p d π E S T φ hp) → Sampling.Cyclic p (d+1)))
    (c : ℕ) (t : List (Subgroup G))

def fieldRow : Row L :=
  schedule p d π e (fun q => inertiaType φ q.val)
    (exterior_active p d π E S T hp hG φ)
    (fun q => MarkedData.width E p q.val) (fun _ => width_le_two E p _) c t

#check fieldRow

theorem field_cost (x : L)
    (read : ∀ q : ↥(I₀), e x q = π (φ.val (Frob q.val)))
    (fixed : c₃ E p + S.card * 2 ≤ c) :
    base^finrank (ZMod p) (stage E p d (π.comp φ.val) T) ≤
      (fieldRow p d π E S T hp hG φ e c t).cost x := by
  exact covered_rank p d π E φ.val ((marked_lc φ).comp π) hp S T (I₀)
    (fun _ hq => ((mem_exterior p d π E S T hp φ).mp hq).1)
    (fun _ h ht hs => (mem_exterior p d π E S T hp φ).mpr ⟨h,ht,hs⟩)
    (fun q => inertiaType φ q.val) (exterior_active p d π E S T hp hG φ)
    (fun q => (marked_inertiaImage_eq φ q.val).symm) e x read fixed t


end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.live_type
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.mem_exterior
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.exterior_active
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.fieldRow
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.field_cost
