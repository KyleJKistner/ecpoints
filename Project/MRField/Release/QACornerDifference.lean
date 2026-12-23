import MRField.Release.QACornerFrobenius
import MRField.Release.QACornerCokernel
import MRField.Release.QACornerGeometry
import MRField.Release.QACornerMatch
import MRField.Residual

/-! # Surjectivity of Frobenius minus the identity

On taking the order of the character value as a power, the action on a
fixed trace-zero tuple is untwisted on every coordinate. This works
uniformly in the character and does not discard a kernel of the scale.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8800
namespace QACorner.Kummer
open MRField MRField.Orbit MRField.Arch MRScout MRScout.Selected MRScout.Lattice
open OAI.NumberTheory.Transcendence Arith Arith.Local
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p t : ℕ} [hp : Fact p.Prime] (φ : SAV.GK K →* Indices p t) (hc : IsLocallyConstant φ)
    {r : Nat.Primes} (i : qbar →+* Qpbar r.val)
local notation "J" => number K
local notation "H" => localGal J i
local notation "τ" => localMap (k := K) i
local notation "α" => Change.model A φ hc
local notation "D" => Change.D A p t K
local notation "X" => AddCommGroup.primaryComponent (Change.fibre A p t K) p
local notation "ram" => ramified p t (pointAction A K) φ hc
local notation "op" => Primary.operator p D
local notation "L" => Primary.stable p (Ramified.stable ram)
local notation "β" => Primary.action p α
local notation "R" => resCard J i
variable (ok : Good.Frobenius A p r) (g : localGal (number K) i)
    (hg : IsGeoFrob g.val (resCard (number K) i))
local notation "diff" => (DiscreteAction.act β (τ g) - 1 : AddMonoid.End X)

theorem fix_powers {G U B : Type} [Group G] [TopologicalSpace G] [Group B]
    [AddCommGroup U] (ρ : DiscreteAction G U) (f : B →* G)
    (u : B) (n : ℕ) (x : (ρ.act (f u) - 1).ker) : ρ.act (f (u^n)) x.val = x.val := by
  have hx : ρ.act (f u) x.val = x.val :=
    sub_eq_zero.mp (show ρ.act (f u) x.val - x.val = 0 from x.property)
  induction n with
  | zero => rw [pow_zero,map_one,map_one]; rfl
  | succ n ih => rw [pow_succ,map_mul,map_mul,end_mul,hx,ih]

theorem coord_fixed (a : SAV.GK K) (ha : φ a = 1) (x : X) (hx : (β).act a x = x)
    (j : Indices p t) :
    (pointAction A K).act a (x.val.val j) = x.val.val j ∧ ∃ n : ℕ, p^n • x.val.val j = 0 := by
  constructor
  · have eq : (α).act a x.val = x.val := congrArg Subtype.val hx
    have h := congrFun (congrArg Subtype.val eq) j
    change (pointAction A K).act a (x.val.val ((φ a)⁻¹ * j)) = _ at h
    rwa [ha,inv_one,one_mul] at h
  obtain ⟨n,h⟩ := AddCommGroup.mem_primaryComponent.mp x.property
  exact ⟨n,congrFun (congrArg Subtype.val h) j⟩

include ok hg in
theorem finite_difference : Finite (diff).ker := by
  let m := orderOf (φ (τ g))
  have hm : 0 < m := orderOf_pos _
  let a := τ (g^m)
  have ha : φ a = 1 := by
    change φ (τ (g^m)) = 1
    rw [map_pow,map_pow]
    exact pow_orderOf_eq_one _
  have : Finite (Good.Fixed A p a) :=
    ok i (g^m) (one_lt_pow₀ (one_lt_resCard J i) hm.ne') (hg.pow m)
  let coord (x : (diff).ker) (j : Indices p t) : Good.Fixed A p a :=
    ⟨x.val.val.val j,coord_fixed A φ hc a ha x.val (fix_powers β τ g m x) j⟩
  exact Finite.of_injective coord fun _ _ h => Subtype.ext (Subtype.ext
    (Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j))))

include ok hg in
theorem difference_onto : Function.Surjective (diff) := by
  refine onto_of_finite_kernel (p := p) op diff
    (divide_primary (fun n => Orbit.divisible A (LastStep p t) (pow_pos hp.out.pos n))) ?_
    (fun n => Primary.finite p (Orbit.finite_level p t A n))
    (Primary.exhausts ram) ?_ (finite_difference A φ hc i ok g hg)
  · intro x
    obtain ⟨n,h⟩ := AddCommGroup.mem_primaryComponent.mp x.property
    exact ⟨n,Subtype.ext h⟩
  · intro x
    change (β).act (τ g) (op x) - op x = op ((β).act (τ g) x - x)
    rw [map_sub]
    exact congrArg (· - op x) (DFunLike.congr_fun (L (τ g)).eq x)

end QACorner.Kummer
#print axioms QACorner.Kummer.fix_powers
#print axioms QACorner.Kummer.coord_fixed
#print axioms QACorner.Kummer.finite_difference
#print axioms QACorner.Kummer.difference_onto
