import Bridge.CommonHistoryMarkProfile

/-!
# The orientation bijection respects every frozen Kummer reading
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.Marking
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic hiding Frob


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)
open ECPoints.PowerLocal.Replacement
open ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Curve
open ECPoints.PowerLocal.Box
open scoped Topology

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {p : Nat.Primes} {k n : ℕ} {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    {q : Nat.Primes} (div : p.val ^ (n+1) ∣ q.val - 1)

local notation "N" => p.val ^ (n+1)
local notation "M" => p.val ^ (k+1)

open ECPoints.PowerLocal ECPoints.Conductor
open ECPoints.Global.NorthBridge (Frob)

/-- Outside the split locus there is no admissible draw, and a
dummy bijection is convenient for maps on the full product. -/
def chart (T : InertiaType ℓ C n k) (hk : k ≤ n) (q : Nat.Primes) :
    (ZMod (N))ˣ ≃ Generator C := by
  classical
  by_cases h : (N) ∣ q.val - 1
  · exact (exists_chart T hk h).choose
  · let s := C.isCyclic_iff_exists_zpowers_eq_top.mp T.cyclic
    exact identify T ⟨s.choose,s.choose_spec⟩

theorem chart_spec (τ : GQ) :
    actual T div (chart T hk q (level p n τ)) =
      oriented (split hk div) (level p k τ)⁻¹ := by
  unfold chart
  simp only [div,↓reduceDIte]
  exact (exists_chart T hk div).choose_spec τ

variable (B : Finset Nat.Primes) (out : q ∉ B)
local notation "Ψ" => Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B

include out in
theorem labels_read (τ : GQ) (g : BaseGal p n) (eq : g.val = τ⁻¹ * Frob q * τ)
    (i : B) :
    (oriented (split hk div) (level p k τ)⁻¹) (Frob i.val) =
      Kummer.coordinate (M) (Ψ g i) := by
  have ne : i.val ≠ q := fun h => out (h ▸ i.property)
  apply conjugate p k (split hk div) τ (Mode.root_pow p _ i.val) ne
  rw [← eq,Kummer.coordinate_eq,Kummer.labels_apply,div_mul_cancel₀ _
    (nonzero (Mode.root_pow p _ i.val))]

include div out in
theorem tame_iff (τ : GQ) (g : BaseGal p n) (eq : g.val = τ⁻¹ * Frob q * τ)
    (z : B → Multiplicative (ZMod (M))) :
    tameReading p k ℓ B (q,(chart T hk q (level p n τ)).val) = z ↔
      Ψ g = fun i => Kummer.encode (M) (z i) := by
  have h (i : B) : tameReading p k ℓ B (q,(chart T hk q (level p n τ)).val) i =
      Kummer.coordinate (M) (Ψ g i) := by
    rw [tameReading,dite_eq_left (allowed T div _)]
    change actual T div (chart T hk q (level p n τ)) (Frob i.val) = _
    rw [chart_spec]
    exact labels_read hk div B out τ g eq i
  constructor
  · intro e
    funext i
    exact ((Kummer.coordinate (M)).eq_symm_apply).mpr ((h i).symm.trans (congrFun e i))
  · intro e
    funext i
    rw [h,e]
    exact (Kummer.coordinate (M)).apply_symm_apply (z i)

#print axioms tame_iff

end ECPoints.Conductor.HaarFinite.Marking
