import MRField.Release.QADualityCriterion

/-!
# Extending point support from integral to p-adic coefficients

Each test is indexed by a fixed point and an integer-valued functional.
Only integral linear combinations require an adjoint support theorem.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 510000
namespace QADuality
open MRField DiscreteAction MRScout.Lattice
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {D : AddMonoid.End M}
    {p e : ℕ} [hp : Fact p.Prime] (r : Ramified ρ D p e)
local notation "X" => AddCommGroup.primaryComponent M p
local notation "σ" => Primary.action p ρ
local notation "E" => Primary.operator p D
namespace Fixed
variable {I : Type} [Fintype I] (U : I → AddMonoid.End M) (hs : ∀ i, ρ.stable (U i))
    (hc : ∀ i, Commute (U i) D) (c : I → ℤ_[p])

def row (q : ρ.fixed × (ρ.fixed →+ ℤ)) (i : I) : ℤ :=
  q.2 (restrict (hs i) q.1)

def linear (b : I → ℤ) : AddMonoid.End M := ∑ i, b i • U i

private def evalAll (x : M) : AddMonoid.End M →+ M := ⟨⟨fun u => u x,rfl⟩,fun _ _ => rfl⟩

theorem linear_val (b : I → ℤ) (x : ρ.fixed) :
    (∑ i, b i • restrict (hs i) x : ρ.fixed).val = linear U b x.val := by
  change ρ.fixed.subtype _ = evalAll x.val (∑ i, b i • U i)
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul]
  rfl

theorem linear_test (b : I → ℤ) (x : ρ.fixed) (f : ρ.fixed →+ ℤ) :
    f (∑ i, b i • restrict (hs i) x) = ∑ i, row U hs (x,f) i • b i := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,mul_comm]
  rfl

theorem row_zero (b : I → ℤ) (h : ∀ x ∈ ρ.fixed, IsOfFinAddOrder (linear U b x))
    (q : ρ.fixed × (ρ.fixed →+ ℤ)) : ∑ i, row U hs q i • b i = 0 := by
  obtain ⟨x,f⟩ := q
  rw [← linear_test]
  apply Integer.zero
  obtain ⟨n,hn,en⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h x.val x.prop)
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,Subtype.ext ?_⟩
  change n • (∑ i, b i • restrict (hs i) x : ρ.fixed).val = 0
  rw [linear_val,en]

theorem linear_torsion [Module.Finite ℤ ρ.fixed] (b : I → ℤ)
    (h : ∀ q, ∑ i, row U hs q i • b i = 0) : ∀ x ∈ ρ.fixed, IsOfFinAddOrder (linear U b x) := by
  intro x hx
  let y : ρ.fixed := ⟨x,hx⟩
  have t := Integer.torsion _ (fun f => (linear_test U hs b y f).trans (h (y,f)))
  obtain ⟨n,hn,en⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,?_⟩
  change n • linear U b y.val = 0
  rw [← linear_val U hs]
  exact congrArg Subtype.val en

variable {τ : DiscreteAction G M} (r' : Ramified τ D p e) (V : I → AddMonoid.End M)
    (hs' : ∀ i, τ.stable (V i)) (hc' : ∀ i, Commute (V i) D)
    (adj : ∀ b : I → ℤ, (∀ y ∈ τ.fixed, IsOfFinAddOrder (linear V b y)) →
      ∀ x ∈ ρ.fixed, IsOfFinAddOrder (linear U b x))

include adj in
theorem null_transfer [Module.Finite ℤ τ.fixed] (h : Null V hs' c) : Null U hs c := by
  intro x f
  apply Integer.transfer (row V hs') (row U hs (x,f)) _ c
  · exact fun q => h q.1 q.2
  · intro b hb
    exact row_zero U hs b (adj b (linear_torsion V hs' b hb)) _

include adj hc hc' hs hs' in
theorem reflect [Module.Finite ℤ ρ.fixed] [Module.Finite ℤ τ.fixed]
    (sur : Function.Surjective D) (h : Invisible r' (expansion V c)) :
    Invisible r (expansion U c) :=
  invisible_of_null r U hs hc c (null_transfer U hs c V hs' adj
    (fixed_test r' V hs' hc' c sur h))

end Fixed
end QADuality
#print axioms QADuality.Fixed.linear_torsion
#print axioms QADuality.Fixed.null_transfer
#print axioms QADuality.Fixed.reflect
