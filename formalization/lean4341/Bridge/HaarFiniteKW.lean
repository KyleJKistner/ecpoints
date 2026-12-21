import Bridge.HaarFinitePatch
import Bridge.PowerLocalCyclFix

/-!
# Kronecker–Weber for odd abelian p-groups

Every locally constant map into a finite abelian p-group, for p odd,
is a product of finitely many prime-power cyclotomic factors. In
particular the number field cut out by any marked extension lies in
a cyclotomic field. No conductor asymptotic is needed here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8600

namespace ECPoints.Conductor.HaarFinite.Patching
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.PowerLocal ECPoints.Global.NorthBridge ECPoints.Statement
open Filter
open scoped Topology Classical

variable (p : Nat.Primes) {G : Type} [CommGroup G]

section Characters
variable [Finite G] (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  (f : GQ →* G) (lc : IsLocallyConstant f)

include hp hG lc in
theorem product_formula :
    ∃ (n : ℕ) (s : Finset Nat.Primes) (h : Nat.Primes → GQ →* G),
      f = ∏ q ∈ s, h q ∧
      (∀ q, IsLocallyConstant (h q)) ∧
      (∀ q, ∀ i ∈ inertia q, h q (loc q i) = f (loc q i)) ∧
      (∀ q r, q ≠ r → ∀ i ∈ inertia r, h q (loc r i) = 1) ∧
      (∀ q g, Wild.modPower p n g = 1 → cycl₁ q g = 1 → h q g = 1) := by
  obtain ⟨a,ha⟩ := hG.exists_card_eq
  have hpow : ∀ x : G, x ^ (p.val^(a+1)) = 1 := by
    intro x
    rw [pow_succ,← ha, pow_mul, pow_card_eq_one', one_pow]
  choose h l m u c using separate p hp hG (a+1) (Nat.succ_pos _) hpow f lc
  let fin := eventually_cofinite.mp (unramified_eventually f lc)
  let s := fin.toFinset
  refine ⟨a+1,s,h,?_,l,m,u,c⟩
  refine determined f _ lc (product_lc h l s) ?_
  intro q i hi
  rw [MonoidHom.finsetProd_apply]
  by_cases hq : q ∈ s
  · rw [Finset.prod_eq_single_of_mem q hq (fun r _ hr => u r q hr i hi)]
    exact (m q i hi).symm
  · have hq' : ∀ j ∈ inertia q, f (loc q j) = 1 := by
      by_contra hn
      exact hq (fin.mem_toFinset.mpr hn)
    rw [hq' i hi]
    exact (Finset.prod_eq_one (fun r hr => u r q (fun e => hq (e ▸ hr)) i hi)).symm

include hp hG lc in
theorem kernel_containment :
    ∃ m : ℕ, 0 < m ∧ (cyclotomicSubfield m).fixingSubgroup ≤ f.ker := by
  obtain ⟨n,s,h,prod,_,_,_,kill⟩ := product_formula p hp hG f lc
  obtain ⟨m,hm,fix⟩ := CyclFix.exists_modulus p n s
  refine ⟨m,hm,fun g hg => ?_⟩
  obtain ⟨hw,ht⟩ := fix g hg
  rw [MonoidHom.mem_ker,prod,MonoidHom.finsetProd_apply]
  exact Finset.prod_eq_one (fun q hq => kill q g hw (ht q hq))

end Characters

/-- Exactly the field-containment input used by ConductorSieveHyp.kw. -/
theorem marked_kw [Fintype G] (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) (φ : MarkedExt G) :
    ∃ m : ℕ, 0 < m ∧ fixedField φ ≤ cyclotomicSubfield m := by
  have lc : IsLocallyConstant φ.val := by
    let : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    exact (IsLocallyConstant.iff_continuous _).mpr φ.property.1
  obtain ⟨m,hm,hk⟩ := kernel_containment p hp hG φ.val lc
  exact ⟨m,hm,(IntermediateField.fixedField_antitone hk).trans_eq
    (InfiniteGalois.fixedField_fixingSubgroup _)⟩

end ECPoints.Conductor.HaarFinite.Patching

#print axioms ECPoints.Conductor.HaarFinite.Patching.product_formula
#print axioms ECPoints.Conductor.HaarFinite.Patching.kernel_containment
#print axioms ECPoints.Conductor.HaarFinite.Patching.marked_kw
