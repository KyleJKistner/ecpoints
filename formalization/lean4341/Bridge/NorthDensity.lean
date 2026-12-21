import Bridge.NorthQuotient
import Bridge.CyclicReciprocity
import Bridge.UnramifiedFrobenius

/-!
# Existence of primes with a prescribed Frobenius image

The assembled topological Chebotarev theorem gives a geometric
Frobenius for a varying local embedding. Invert it, conjugate to the
North embedding and compare with the fixed arithmetic Frobenius
modulo inertia. This gives infinitely many primes for every prescribed
element of a locally constant image. It supplies no asymptotic estimate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

theorem frobeniusDensity : FrobeniusDensity :=
  @FrobeniusDensity.assemblyStep (@Thesis.assemblyStepLTheory.{0}) Cyclic.reciprocity

def Frob (q : Nat.Primes) : North.GQ := North.loc q (North.frob q)

variable {T : Type*} [Monoid T] (r : North.GQ →* T) (lc : IsLocallyConstant r)

include lc in
lemma unramified_eventually :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ i ∈ North.inertia q, r (North.loc q i) = 1 := by
  let f := r.comp absolute.symm.toMulEquiv.toMonoidHom
  have hf : IsLocallyConstant f := lc.comp_continuous absolute.continuous_invFun
  obtain ⟨L,_,hL⟩ := exists_GK_eq f.ker (hf {1})
  filter_upwards [eventually_inertia_le L] with q hq i hi
  rw [local_inertia_eq] at hi
  have hm : resQ (point q) i ∈ GK L := hq (point q) hi
  rw [hL,← absolute_loc,MonoidHom.mem_ker] at hm
  change r (absolute.symm (absolute (North.loc q i))) = 1 at hm
  rwa [ContinuousMulEquiv.symm_apply_apply] at hm

variable {q : Nat.Primes}

lemma geometric_times_frob (j : North.GLoc q) (hj : IsGeoFrob j q) :
    j * North.frob q ∈ North.inertia q := by
  erw [local_inertia_eq,← ker_absDegree,MonoidHom.mem_ker,map_mul]
  erw [isGeoFrob_abs_iff.mp hj,(arithmetic_iff q _).mp (North.froben_frob q),
    ofAdd_neg,inv_mul_cancel]

lemma invert_geometric (h : ∀ i ∈ North.inertia q, r (North.loc q i) = 1)
    (j : North.GLoc q) (hj : IsGeoFrob j q) :
    r (North.loc q j⁻¹) = r (Frob q) := by
  have hi := h _ (geometric_times_frob j hj)
  calc
    _ = r (North.loc q j⁻¹) * r (North.loc q (j * North.frob q)) := by rw [hi,mul_one]
    _ = _ := by rw [← map_mul,← map_mul,inv_mul_cancel_left]; rfl

lemma toNorth_shift {ι : qbar →+* Qpbar q} (j : North.GLoc q) (σ : GK Bottom)
    (h : resQ ι j = σ.val) :
    toNorth σ = (shift q ι)⁻¹ * North.loc q j * shift q ι := by
  apply absolute.injective
  exact (absolute.apply_symm_apply σ.val).trans (h.symm.trans (shifted_loc q ι j).symm)

include lc in
theorem frequently_frob (g : North.GQ) :
    ∃ᶠ q : Nat.Primes in cofinite, ∃ a : North.GQ, r (a⁻¹ * Frob q * a) = r g := by
  intro hn
  let _ : FrobeniusDensity := frobeniusDensity
  have dense := FrobeniusDensity.dense Bottom _ (hn.and (unramified_eventually r lc))
  let U : Set (GK Bottom) := {σ | r (toNorth σ)⁻¹ = r g}
  have ho : IsOpen U :=
    (lc.comp_continuous (continuous_toNorth.inv)) {r g}
  have ne : U.Nonempty := by
    refine ⟨Detection.bottom (absolute g⁻¹),?_⟩
    change r (toNorth (Detection.bottom (absolute g⁻¹)))⁻¹ = r g
    rw [toNorth_back,inv_inv]
  obtain ⟨σ,⟨q,⟨bad,hu⟩,ι,_,j,⟨_,hj⟩,he⟩,hm⟩ := dense.exists_mem_open ho ne
  rw [resCard_bot] at hj
  apply bad
  refine ⟨shift q ι,?_⟩
  change r (toNorth σ)⁻¹ = r g at hm
  erw [toNorth_shift _ σ he,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,← map_inv,
    map_mul,map_mul,invert_geometric r hu _ hj,← map_mul,← map_mul] at hm
  exact hm

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.frequently_frob
