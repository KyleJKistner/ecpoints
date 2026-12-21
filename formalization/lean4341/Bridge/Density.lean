import Bridge.Descent
import Bridge.Frequency

/-!
# Same limiting mass for simultaneous stability and no rank growth

The input about subfields is pointwise for each fixed cyclic degree-p
field. No summation over a growing set of exceptional fields occurs.
Nonnegative weights permit multiplicities from marked extensions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open scoped Classical Topology
namespace ECPoints.Curve
open Reduction PrimeSubfield Frequency Filter

variable {ι α : Type*} (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (hi : (residual E p).IsIrreducible)
  (F : ι → Fields) [∀ i, NumberField (F i)] [∀ i, IsGalois ℚ (F i)]
  (hG : ∀ i, IsPGroup p.val Gal(F i/ℚ)) {d : ℕ} (hd : 0 < d) (he : ∀ i, Exponent (F i) d)
  (l : Filter α) (A : α → Finset ι) (v : α → ι → ℝ)
  (hw : ∀ a i, i ∈ A a → 0 ≤ v a i)
  (hB : ∀ B : Fields, Cyclic p.val B →
    Tendsto (fun a => mass (A a) (v a) (fun i => B ≤ F i)) l (𝓝 0))

def rankMass (a : α) := mass (A a) (v a) (fun i => rank E ℚ = rank E (F i))
def stableMass (a : α) := mass (A a) (v a) (fun i => AllStable E (F i))

include hi hG hd he hw hB in
theorem stability_error :
    Tendsto (fun a => rankMass E F A v a - stableMass E F A v a) l (𝓝 0) := by
  obtain ⟨T,ht,hc,h⟩ := outside_iff E p hi d hd
  apply transfer (fun i => rank E ℚ = rank E (F i)) (fun i => AllStable E (F i))
    (fun B i => B ≤ F i) l A v hw ht.toFinset (fun i hs => hs.1.2.1)
  · intro i ha
    exact (h (F i) (hG i) (he i) (fun B hb => ha B (ht.mem_toFinset.mpr hb))).1.mpr
  · exact fun B hb => hB B (hc B (ht.mem_toFinset.mp hb))

include hi hG hd he hw hB in
theorem same_frequency (c : ℝ) :
    Tendsto (rankMass E F A v) l (𝓝 c) ↔ Tendsto (stableMass E F A v) l (𝓝 c) :=
  same_limit l (stability_error E p hi F hG hd he l A v hw hB)

end ECPoints.Curve

#print axioms ECPoints.Curve.stability_error
#print axioms ECPoints.Curve.same_frequency
