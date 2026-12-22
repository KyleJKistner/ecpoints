import Bridge.ProcyclicTiltApplyDeletion
import Bridge.ProcyclicTiltEndpointPairs

/-!
# Compare actual prefix marks with the truncated cumulative product
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Fourier
open ECPoints.Exclusion ECPoints.PowerLocal.Conditioning
open ECPoints.Curve.Record (Cycle UnramClass classes)
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (K : Key G p d) (i : Fin K.m) (j n : ℕ)
    (H : InertiaType π (K.C i) n j)
    (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)
    (test : Bool) (r : Nat.Primes × G → Prop)
    (rule : ∀ q g, r (q,g) ↔ Modes.gate E p d (j+1) ξ z test (Harmonic.Frob q))
    (S' : PrimeSet) (le : ({p} ∪ S : PrimeSet) ⊆ S') (t : ℝ)
local notation "α₀" => Key.labels K i
local notation "J₀" => Key.C K i
local notation "S₀" => (singleton p ∪ S : PrimeSet)
local notation "Y₁" => markedPairs E p d j n ξ z test S' t (Key.C K i)
local notation "f₁" => tameReading p d π (Key.fixed K)
local notation "q₁" => Interval.below p d π E S K i r t
local notation "N₁" => Interval.cumulative p d π E S K i r t

omit [Fintype G] in
theorem read_iff (q : Nat.Primes) (g : G) (h : orderOf g ∣ q.val - 1) :
    (f₁) (q,g) = (α₀) ↔ ∀ v : ↥K.fixed,
      π (Orientation.conductor.factor q g h (North.loc v.val (North.frob v.val))) =
        K.labels i v := by
  rw [tameReading,dite_eq_left h]
  exact funext_iff

include H rule le in
theorem match_iff (ht : 0 ≤ t) (q : Nat.Primes) (g : G) :
    (q,g) ∈ (q₁) ∧ q ∉ S' ↔ (q,g) ∈ (Y₁) ∧ (f₁) (q,g) = (α₀) := by
  rw [Interval.mem_below p d π E S K i r ht,markedPairs,Finset.mem_product,splitPrimes,
    Finset.mem_filter,Harmonic.Pivot.mem_primes _ _ _ ht,Harmonic.Pivot.generators,
    Finset.mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨⟨lt,⟨_,hw,gen,hd,read⟩,yes⟩,out⟩
    have div := hd
    rw [H.order_eq ⟨g,gen⟩] at div
    exact ⟨⟨⟨⟨lt,out,div⟩,hw,(rule q g).mp yes⟩,gen⟩,
      (read_iff p d π K i q g hd).mpr read⟩
  rintro ⟨⟨⟨⟨lt,out,div⟩,hw,yes⟩,gen⟩,read⟩
  have he : orderOf g = p.val ^ (n+1) := H.order_eq ⟨g,gen⟩
  have hd : orderOf g ∣ q.val - 1 := he.symm ▸ div
  have ne : g ≠ 1 := fun h => by
    rw [h,orderOf_one] at he
    exact (one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero n)).ne he
  refine ⟨⟨lt,⟨?_,hw,gen,hd,(read_iff p d π K i q g hd).mp read⟩,(rule q g).mpr yes⟩,out⟩
  have hout : q ∉ (S₀) := fun h => out (le h)
  change g ∈ Tame.labels G (S₀) q
  rw [Tame.labels,ite_eq_right hout]
  exact mem_filter.mpr ⟨mem_univ _,ne,hd⟩

theorem filtered_count {A L : Type*} [CommGroup L] (s t : Finset A)
    (f : A → L) (v : L) (rel : ∀ a, a ∈ s ↔ a ∈ t ∧ f a = v) :
    (s.card : ℝ) = Fourier.count t f v := by
  unfold Fourier.count
  apply congrArg (Nat.cast (R := ℝ))
  apply congrArg Finset.card
  ext x
  rw [Finset.mem_filter]
  exact rel x

include H rule le in
theorem trim (ht : 0 ≤ t) :
    |(N₁) - Fourier.count (Y₁) (f₁) (α₀)| ≤ S'.card * (Nat.card G : ℝ) := by
  have he : (((q₁).filter (fun x => x.1 ∉ S')).card : ℝ) = Fourier.count (Y₁) (f₁) (α₀) := by
    apply filtered_count
    rintro ⟨q,g⟩
    exact Finset.mem_filter.trans (match_iff p d π E S K i j n H ξ z test r rule S' le t ht q g)
  have h := delete S' (q₁)
  rw [he] at h
  exact h

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.read_iff
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.match_iff
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Application.trim
