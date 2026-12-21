import Selmer.LineFixedField

/-!
# Quadratic characters over a cyclotomic base

A character of a subgroup need not extend to the ambient group. We
work directly on the subgroup, and descend to its image in the fixed
diagonal group. For the subgroup fixing a cyclotomic level, no assumption
on the order of the level character outside the subgroup is required.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Primitive Trials Filter Fintype
open scoped Classical

variable {Γ G C : Type} [Group Γ] [Group G] [CommGroup C] {k : Type*} [Field k]
  {A : Plane Γ k} {η : Γ →* C} {z x : Γ → k}

namespace Record
variable (M : Record A η z x G)

def diagonalOn (S : Subgroup M.Q) := M.plane.residual.comp S.subtype

theorem diagonal_le (S : Subgroup M.Q) :
    (M.diagonalOn S).range ≤ A.residual.range := by
  intro d hd
  obtain ⟨u,rfl⟩ := MonoidHom.mem_range.mp hd
  obtain ⟨g,hg⟩ := M.onto u.val
  apply MonoidHom.mem_range.mpr
  refine ⟨g,?_⟩
  change A.residual g = M.plane.residual u.val
  rw [← hg]
  rfl

/-- The relative image is the same at a fixed level for every tested
class. Its elements are the two residual characters on the kernel of η. -/
theorem diagonal_level :
    (M.diagonalOn M.character.ker).range = (A.residual.comp η.ker.subtype).range := by
  apply le_antisymm
  · intro d hd
    obtain ⟨u,rfl⟩ := MonoidHom.mem_range.mp hd
    obtain ⟨g,hg⟩ := M.onto u.val
    have hs : M.character u.val = 1 := MonoidHom.mem_ker.mp u.property
    rw [← hg] at hs
    refine MonoidHom.mem_range.mpr ⟨⟨g,MonoidHom.mem_ker.mpr hs⟩,?_⟩
    change A.residual g = M.plane.residual u.val
    rw [← hg]
    rfl
  · intro d hd
    obtain ⟨u,rfl⟩ := MonoidHom.mem_range.mp hd
    exact MonoidHom.mem_range.mpr ⟨⟨M.π u.val,u.property⟩,rfl⟩

/-- An element in the diagonal kernel whose level coordinate has odd
order has odd order even after recording both cocycles and the shear. -/
theorem test_odd (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (gen : M.Generated) (hz : A.Closed z) (u : M.Q)
    (h : M.plane.residual u = 1) (e : ∃ n : ℕ, Odd n ∧ M.character u ^ n = 1) :
    ∃ n : ℕ, Odd n ∧ u ^ n = 1 := by
  obtain ⟨g,rfl⟩ := M.onto u
  have ker : g ∈ A.residual.rangeRestrict.ker := MonoidHom.mem_ker.mpr (Subtype.ext h)
  obtain ⟨l,m⟩ := Plane.residual_kernel ker
  obtain ⟨n,hn,level⟩ := e
  change η g ^ n = 1 at level
  obtain ⟨j,hj⟩ := prime (-(2 : k)⁻¹)
  let p := 2*j+1
  have hp : Odd p := ⟨j,rfl⟩
  have zero : (p : k) = 0 := by
    unfold p
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,hj,mul_neg,
      mul_inv_cancel₀ odd,neg_add_cancel]
  refine ⟨n*p,hn.mul hp,?_⟩
  rw [← map_pow]
  obtain ⟨b,s⟩ := Plane.additive_powers hz l m (n*p)
  have t := (Plane.additive_powers M.closed l m (n*p)).2
  rw [Nat.cast_mul,zero,mul_zero,zero_mul] at b s t
  exact M.unramified _ (gen _ (by rw [map_pow,l,one_pow]) (by rw [map_pow,m,one_pow])
    b (by rw [map_pow,pow_mul,level,one_pow]) s) t

def RelativeQuadratics (S : Subgroup M.Q) : Prop :=
  ∀ (D : Type) [Group D] (_ : ∀ d : D, d ^ 2 = 1) (χ : S →* D),
    ∃ ψ : (M.diagonalOn S).range →* D, ψ.comp (M.diagonalOn S).rangeRestrict = χ

theorem relative_quadratic (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (gen : M.Generated) (hz : A.Closed z) (S : Subgroup M.Q)
    (level : ∀ u : S, M.plane.residual u.val = 1 →
      ∃ n : ℕ, Odd n ∧ M.character u.val ^ n = 1) :
    M.RelativeQuadratics S := by
  intro D _ order χ
  have ker : (M.diagonalOn S).rangeRestrict.ker ≤ χ.ker := by
    intro u hu
    have h : M.plane.residual u.val = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hu)
    obtain ⟨n,⟨a,ha⟩,e⟩ := M.test_odd prime odd gen hz u.val h (level u h)
    have f := congrArg χ (show u ^ n = 1 from Subtype.ext e)
    rw [map_pow,map_one,ha,pow_succ,pow_mul,order,one_pow,one_mul] at f
    exact MonoidHom.mem_ker.mpr f
  refine ⟨(M.diagonalOn S).rangeRestrict.liftOfSurjective
    (M.diagonalOn S).rangeRestrict_surjective ⟨χ,ker⟩,?_⟩
  exact MonoidHom.liftOfRightInverse_comp _ _ _ _

theorem subgroup_quadratic (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (gen : M.Generated) (hz : A.Closed z) (level : A.OddLevel η)
    (S : Subgroup M.Q) : M.RelativeQuadratics S := by
  apply M.relative_quadratic prime odd gen hz S
  intro u hu
  obtain ⟨g,hg⟩ := M.onto u.val
  rw [← hg] at hu ⊢
  have h : g ∈ A.residual.rangeRestrict.ker := MonoidHom.mem_ker.mpr (Subtype.ext hu)
  obtain ⟨l,m⟩ := Plane.residual_kernel h
  exact level g l m

/-- The relative statement at the cyclotomic subgroup does not require
an absolute quadratic character or an odd-order assumption on η. -/
theorem level_quadratic (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (gen : M.Generated) (hz : A.Closed z) : M.RelativeQuadratics M.character.ker := by
  apply M.relative_quadratic prime odd gen hz M.character.ker
  exact fun u _ => ⟨1,odd_one,by rw [pow_one]; exact MonoidHom.mem_ker.mp u.property⟩

/-- A further extension with odd kernel cannot introduce relative
quadratic characters. Only odd order of the kernel elements and
surjectivity are needed. -/
theorem further {S : Subgroup M.Q} (rel : M.RelativeQuadratics S)
    {T : Type} [Group T] (f : T →* S) (onto : Function.Surjective f)
    (oddKer : ∀ t ∈ f.ker, ∃ n : ℕ, Odd n ∧ t ^ n = 1)
    {D : Type} [Group D] (order : ∀ d : D, d ^ 2 = 1) (χ : T →* D) :
    ∃ ψ : (M.diagonalOn S).range →* D,
      ψ.comp ((M.diagonalOn S).rangeRestrict.comp f) = χ := by
  have ker : f.ker ≤ χ.ker := by
    intro u hu
    obtain ⟨n,⟨a,ha⟩,e⟩ := oddKer u hu
    have h := congrArg χ e
    rw [map_pow,map_one,ha,pow_succ,pow_mul,order,one_pow,one_mul] at h
    exact MonoidHom.mem_ker.mpr h
  let φ := f.liftOfSurjective onto ⟨χ,ker⟩
  have comp : φ.comp f = χ := MonoidHom.liftOfRightInverse_comp _ _ _ _
  obtain ⟨ψ,fac⟩ := rel D order φ
  exact ⟨ψ,by rw [← MonoidHom.comp_assoc,fac,comp]⟩

def AtLevel : Prop :=
  (M.diagonalOn M.character.ker).range ≤ A.residual.range ∧
  (M.diagonalOn M.character.ker).range = (A.residual.comp η.ker.subtype).range ∧
  M.RelativeQuadratics M.character.ker ∧
  ∀ (T : Type) [Group T] (f : T →* M.character.ker), Function.Surjective f →
    (∀ t ∈ f.ker, ∃ n : ℕ, Odd n ∧ t ^ n = 1) →
    ∀ (D : Type) [Group D] (_ : ∀ d : D, d ^ 2 = 1) (χ : T →* D),
      ∃ ψ : (M.diagonalOn M.character.ker).range →* D,
        ψ.comp ((M.diagonalOn M.character.ker).rangeRestrict.comp f) = χ

theorem at_level (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (gen : M.Generated) (hz : A.Closed z) : M.AtLevel := by
  have h := M.level_quadratic prime odd gen hz
  exact ⟨M.diagonal_le _,M.diagonal_level,h,
    fun _ _ f onto ker _ _ order χ => M.further h f onto ker order χ⟩

end Record

namespace Process

variable {Ω H R : Type*} [Fintype Ω] [AddCommGroup R] [Module k R]
  (B : Process Ω H Γ) (μ : Law Ω) {N : Γ → Filter Γ}

/-- The field restriction available to the analytic comparison is
relative to the current level. It includes arbitrary further extensions
above that level subgroup with odd kernel. -/
def RelativeInputs (X : Classes A R) (N : Γ → Filter Γ) (m : ℕ) (ε : ℚ) : Prop :=
  ∀ t < m, ∀ a, B.good t a → B.ok t a →
    ∃ (G C : Type) (_ : Group G) (_ : Finite G) (_ : CommGroup C)
      (ρ : Γ →* G) (η : Γ →* C) (inertia : Γ → Prop) (degree : ℕ),
      Nat.card G * Nat.card k ≤ degree ∧ LC₁ N ρ ∧
      A.Determinant η ∧ A.Cyclotomic η (X.rep X.z) ∧
      (∀ b, B.seen t b = B.seen t a → A.Width η (B.fr t b)) ∧
      ∀ r, r ∉ X.line → B.stays (X.rep r) t a →
        ∃ M : Record A η (X.rep X.z) (X.rep r) G, M.ρ = ρ ∧
          (∀ u, inertia u → ρ u = 1 ∧ X.rep r u = 0) ∧ M.Generated ∧
          (M.AtLevel → B.ComparisonOn μ M N inertia degree ε t a)

variable {X : Classes A R} {m : ℕ} {ε : ℚ}

theorem specific_of_relative (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (h : B.RelativeInputs μ X N m ε) : B.Specific μ X N m ε := by
  intro t ht a good ok
  obtain ⟨G,C,gr,fin,cg,ρ,η,inertia,d,bound,hρ,det,cyc,width,tests⟩ :=
    h t ht a good ok
  refine ⟨G,C,gr,fin,cg,ρ,η,inertia,d,bound,hρ,det,cyc,width,?_⟩
  intro r out prev
  obtain ⟨M,e,support,gen,cmp⟩ := tests r out prev
  exact ⟨M,e,support,cmp (M.at_level prime odd gen (X.closed X.z))⟩

theorem relative_estimates [Fintype k] (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (lc : ∀ r, LC₁ N (X.rep r)) (h : B.RelativeInputs μ X N m ε) :
    B.Estimates X μ m ε :=
  B.specific_estimates μ odd lc (B.specific_of_relative μ prime odd h)

end Process
end Selmer.Line

#print axioms Selmer.Line.Record.diagonal_level
#print axioms Selmer.Line.Record.relative_quadratic
#print axioms Selmer.Line.Record.subgroup_quadratic
#print axioms Selmer.Line.Record.level_quadratic
#print axioms Selmer.Line.Record.further
#print axioms Selmer.Line.Record.at_level
#print axioms Selmer.Line.Process.relative_estimates
