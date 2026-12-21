import Bridge.ProcyclicSamplingZero

/-!
# Summing the finite count over all attained linear actions of one width

The retained event may couple the abelian side data to the linear
action. No product decomposition of these coordinates is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable {F : Type*} [Group F] [Finite F]

omit [Group F] in
private theorem card_slices {T : Type*} [Fintype T] (r : F → T) (cut : F → Prop) :
    Nat.card {g : F // cut g} =
      ∑ t : T, Nat.card {g : F // cut g ∧ r g = t} := by
  let X := {g : F // cut g}
  let f := fun g : X => r g.val
  have he := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma] at he
  refine he.symm.trans (Finset.sum_congr rfl fun t _ => ?_)
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter cut (fun g => r g = t))

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p

variable [Fintype ι] (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (z : ι → Cycle E p) (hz : LinearIndependent (ZMod p) (classes E p z))
    (ψ : χ.ker →* B) (φ : χ.ker →* F) (hφ : Function.Surjective φ)
    (cut : F → Prop)
    (hcut : ∀ u v : χ.ker, residual E p u.val = residual E p v.val → ψ u = ψ v →
      (cut (φ u) ↔ cut (φ v)))
    (r : F → Module.End (ZMod p) (Leaf p))
    (hr : ∀ u : χ.ker, cut (φ u) → r (φ u) = residual E p u.val)
    (x : F → ι → Leaf p)
    (hx : ∀ u : χ.ker, cut (φ u) → x (φ u) = values E p z u.val)

def Test (g : F) : Prop := readTuple p (r g) (x g) = 0


include hr hx in
omit [Fintype ι] [Finite F] in
theorem test_iff (u : χ.ker) (h : cut (φ u)) :
    Test p r x (φ u) ↔ Vanish E p z u.val := by
  rw [Test,hr u h,hx u h,readTuple_zero]

include hp hi hz hφ hcut hr hx in
omit [Finite F] in
theorem slice (t : Module.End (ZMod p) (V)) :
    Nat.card {g : F // cut g ∧ r g = t} =
      p.val ^ (width p t * Fintype.card ι) *
      Nat.card {g : F // (cut g ∧ Test p r x g) ∧ r g = t} := by
  let c := fun g => cut g ∧ r g = t
  have hc (u v : χ.ker) (h : (L) u.val = (L) v.val) (e : ψ u = ψ v) :
      c (φ u) ↔ c (φ v) := by
    have he := hcut u v h e
    exact ⟨fun ⟨hu,ht⟩ => ⟨he.mp hu,by rw [hr _ (he.mp hu),← h,← hr _ hu,ht]⟩,
      fun ⟨hv,ht⟩ => ⟨he.mpr hv,by rw [hr _ (he.mpr hv),h,← hr _ hv,ht]⟩⟩
  let read := fun g => readTuple p t (x g)
  have hread (u : χ.ker) (hu : c (φ u)) :
      read (φ u) = readTuple p t (values E p z u.val) := by rw [← hx u hu.1]
  refine (coinvariant_count E p χ hp hi z hz ψ φ hφ c hc t read hread 0).trans ?_
  apply congrArg (p.val ^ (width p t * Fintype.card ι) * ·)
  apply Nat.card_congr
  refine (Equiv.subtypeSubtypeEquivSubtypeInter c (fun g => read g = 0)).trans
    (Equiv.subtypeEquivRight fun g => ?_)
  change ((cut g ∧ r g = t) ∧ readTuple p t (x g) = 0) ↔
    ((cut g ∧ readTuple p (r g) (x g) = 0) ∧ r g = t)
  constructor
  · rintro ⟨⟨hg,rfl⟩,hs⟩
    exact ⟨⟨hg,hs⟩,rfl⟩
  · rintro ⟨⟨hg,hs⟩,rfl⟩
    exact ⟨⟨hg,rfl⟩,hs⟩


include hp hi hz hφ hcut hr hx in
theorem width_count (d : ℕ) (hw : ∀ g, cut g → width p (r g) = d) :
    Nat.card {g : F // cut g} =
      p.val ^ (d * Fintype.card ι) * Nat.card {g : F // cut g ∧ Test p r x g} := by
  let : Finite (Module.End (ZMod p) (Leaf p)) :=
    Finite.of_injective (fun r : Module.End (ZMod p) (Leaf p) => (r : Leaf p → Leaf p))
      (fun _ _ h => LinearMap.ext (congrFun h))
  let := Fintype.ofFinite (Module.End (ZMod p) (Leaf p))
  rw [card_slices r cut,card_slices r (fun g => cut g ∧ Test p r x g),Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [slice E p χ hp hi z hz ψ φ hφ cut hcut r hr x hx t]
  by_cases h : Nonempty {g : F // (cut g ∧ Test p r x g) ∧ r g = t}
  · obtain ⟨⟨g,⟨hg,_⟩,rfl⟩⟩ := h
    rw [hw g hg]
  · have := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty,mul_zero,mul_zero]



include hp hi hz hφ hcut hr hx in
theorem pair_count (h₂ : Fintype.card ι = 2) (d : ℕ) (hw : ∀ g, cut g → width p (r g) = d) :
    Nat.card {g : F // cut g} =
      p.val ^ (2 * d) * Nat.card {g : F // cut g ∧ Test p r x g} := by
  simpa only [h₂,mul_comm d 2] using
    width_count E p χ hp hi z hz ψ φ hφ cut hcut r hr x hx d hw

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.test_iff
#print axioms ECPoints.Curve.Sampling.slice
#print axioms ECPoints.Curve.Sampling.width_count
#print axioms ECPoints.Curve.Sampling.pair_count
