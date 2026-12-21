import Selmer.GeoCyclo
import Selmer.CycloArithmetic
import Selmer.TowerBaseline

/-!
# From a cyclotomic action on points to the baseline representation

Use an order action on the geometric points, p-divisibility and residual
coordinates on the first isogeny kernel. No integral Tate module, tower,
matrix representation, or coefficient-level comparison is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Cyclo.Data
open KummerPreimage KummerControl Primitive SwitchRing

variable {J k A : Type} [CommRing J] [StarRing J] [Field k] [Finite k]
  {p : ℕ} (C : Data J k p) (hp : Irreducible p) (size : Nat.card k = p)

include C hp in
omit [Finite k] in
theorem integer_char (i : ℤ) (h : (i : k) = 0) : (p : ℤ) ∣ i := by
  have zero : ∀ n : ℕ, (n : k) = 0 → (p : ℤ) ∣ n := fun n hn =>
    Int.natCast_dvd_natCast.mpr ((cast_zero_iff hp C.char n).mp hn)
  rcases Int.eq_nat_or_neg i with ⟨n,rfl | rfl⟩
  · exact zero n (by simpa using h)
  · exact dvd_neg.mpr (zero n (by simpa using h))

def integralOrder : LocalOrder C.π C.order :=
  C.localOrder (C.prime hp size) (C.integer_char hp)

variable [AddCommGroup A] [Module C.order A]

omit [Finite k] in
theorem commute_order (a : AddMonoid.End A) (h : ∀ x, a (C.rootInOrder • x) = C.rootInOrder • a x)
    (s : C.order) (x : A) : a (s • x) = s • a x := by
  obtain ⟨s,hs⟩ := s
  change s ∈ Subring.closure {C.u} at hs
  induction hs using Subring.closure_induction generalizing x with
  | mem s hs =>
    obtain rfl := Set.mem_singleton_iff.mp hs
    exact h x
  | zero => change a ((0 : C.order) • x) = (0 : C.order) • a x; simp
  | one => change a ((1 : C.order) • x) = (1 : C.order) • a x; simp
  | add s t hs ht es et =>
    change a (((⟨s,hs⟩ : C.order) + ⟨t,ht⟩) • x) = ((⟨s,hs⟩ : C.order) + ⟨t,ht⟩) • a x
    rw [add_smul,map_add,es,et,add_smul]
  | neg s hs es =>
    change a (-(⟨s,hs⟩ : C.order) • x) = -(⟨s,hs⟩ : C.order) • a x
    rw [neg_smul,map_neg,es,neg_smul]
  | mul s t hs ht es et =>
    change a (((⟨s,hs⟩ : C.order) * ⟨t,ht⟩) • x) = ((⟨s,hs⟩ : C.order) * ⟨t,ht⟩) • a x
    rw [mul_smul,es,et,mul_smul]

theorem isogeny_surj (div : ∀ a : A, ∃ b, p • b = a) :
    Function.Surjective ((C.integralOrder hp size).isogeny A) := by
  have he : C.uniformInOrder ∣ (p : C.order) := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change C.projectOrder p = 0
    rw [map_natCast,C.order_char]
  obtain ⟨t,ht⟩ := he
  intro x
  obtain ⟨y,rfl⟩ := div x
  exact ⟨t • y,show C.uniformInOrder • t • y = p • y by
    rw [← mul_smul,← ht,Nat.cast_smul_eq_nsmul]⟩

variable {Γ I : Type*} [Group Γ] {N : Γ → Filter Γ} {M : Γ →* AddMonoid.End A}

structure Geometric (M : Γ →* AddMonoid.End A) (N : Γ → Filter Γ) (I : Type*) where
  prime : Irreducible p
  size : Nat.card k = p
  complete : Complete C.π
  commute : ∀ g x, M g (C.rootInOrder • x) = C.rootInOrder • M g x
  orbit : ∀ x, LC₁ N (fun g => M g x)
  divisible : ∀ a : A, ∃ b, p • b = a
  first : (I → k) ≃+ ((C.integralOrder prime size).isogeny A).ker

namespace Geometric

variable {C} (D : C.Geometric M N I)

abbrev O := C.integralOrder D.prime D.size

abbrev T := D.O.Tate A

def action := D.O.action M (fun g => C.commute_order _ (D.commute g))

def tower : Tower C.π D.action N M :=
  D.O.tower M (fun g => C.commute_order _ (D.commute g))
    (C.isogeny_surj D.prime D.size D.divisible) D.orbit

theorem compatible : D.tower.Compatible :=
  D.O.compatible M (fun g => C.commute_order _ (D.commute g))
    (C.isogeny_surj D.prime D.size D.divisible) D.orbit

variable [Fintype I] [DecidableEq I]

def coordinates : (I → J) ≃ₗ[J] D.T :=
  (D.tower.lift_basis D.O.digits C.ρ C.surj C.kernel D.first
    D.compatible C.uniformizer D.complete).choose

theorem coordinates_spec (x : I → J) :
    D.tower.t 1 (D.coordinates x) = (D.first (C.ρ ∘ x)).val :=
  (D.tower.lift_basis D.O.digits C.ρ C.surj C.kernel D.first
    D.compatible C.uniformizer D.complete).choose_spec x

def matrices (m : ℕ) := baseMatrices D.action D.coordinates (C.fJ m)

variable {H : Type*} [CommGroup H] (ν : Γ →* H)

def level (m : ℕ) : Level C.π m D.action (specialized (D.matrices m) ν 1) :=
  baseLevel D.action D.coordinates (C.fJ m) (C.onto m) (C.ker m) ν

def residual := specialized (baseMatrices D.action D.coordinates C.ρ) ν 1

def residueLevel : Level C.π 1 D.action (D.residual ν) :=
  baseLevel D.action D.coordinates C.ρ C.surj (fun r => by rw [pow_one,C.kernel]) ν

theorem first_apply (x : D.T) :
    (D.first ((D.residueLevel ν).p x)).val = D.tower.t 1 x := by
  change (D.first (C.ρ ∘ D.coordinates.symm x)).val = _
  rw [← D.coordinates_spec,D.coordinates.apply_symm_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [NeZero p] (ν₀ : Γ →* Switches ι p)
def layers (m : ℕ) : Layers (D.matrices m) ν₀ (D.residual ν₀) N C.π m (C.fJ m)
    (Tower.primaryGroup D.compatible) :=
  geometricLayers D.compatible (D.level ν₀ m) (D.residueLevel ν₀)

end Geometric
end Selmer.Cyclo.Data

#print axioms Selmer.Cyclo.Data.isogeny_surj
#print axioms Selmer.Cyclo.Data.Geometric.tower
#print axioms Selmer.Cyclo.Data.Geometric.compatible
#print axioms Selmer.Cyclo.Data.Geometric.coordinates
#print axioms Selmer.Cyclo.Data.Geometric.first_apply
#print axioms Selmer.Cyclo.Data.Geometric.layers
