import Selmer.LineSpecific

/-!
# Uniform quadratic control across levels

The diagonal image is independent of the history, level and tested
class. The entire extension above it need not split. We assume that
the cyclotomic character has odd order on the diagonal kernel and
that the old field has no generators other than the indicated action,
level and scalar coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Primitive Trials Filter Fintype
open scoped Classical

variable {Γ G C : Type} [Group Γ] [Group G] [CommGroup C] {k : Type*} [Field k]
  {A : Plane Γ k} {η : Γ →* C} {z x : Γ → k}

namespace Plane

def residual (A : Plane Γ k) : Γ →* (kˣ × kˣ) :=
  A.l.toHomUnits.prod A.m.toHomUnits

def OddLevel (A : Plane Γ k) (η : Γ →* C) : Prop :=
  ∀ u, A.l u = 1 → A.m u = 1 → ∃ n : ℕ, Odd n ∧ η u ^ n = 1

/-- For a cyclotomic level, the exponent here can be a power of p. -/
theorem oddLevel_of_det {n : ℕ} (odd : Odd n)
    (det : ∀ u, A.l u * A.m u = 1 → η u ^ n = 1) : A.OddLevel η := by
  intro u l m
  exact ⟨n,odd,det u (by rw [l,m,one_mul])⟩

theorem residual_kernel {u : Γ} (h : u ∈ A.residual.rangeRestrict.ker) :
    A.l u = 1 ∧ A.m u = 1 := by
  have e : A.residual u = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp h)
  exact ⟨congrArg (fun x => (x.1 : k)) e,congrArg (fun x => (x.2 : k)) e⟩

theorem additive_powers (hz : A.Closed z) {u : Γ} (l : A.l u = 1) (m : A.m u = 1)
    (n : ℕ) : A.b (u^n) = (n : k) * A.b u ∧ z (u^n) = (n : k) * z u := by
  induction n with
  | zero =>
    have a := A.mul 1 1
    have b := hz 1 1
    rw [one_mul,map_one,map_one,one_mul,mul_one] at a
    rw [one_mul,map_one,one_mul] at b
    rw [pow_zero,Nat.cast_zero,zero_mul,zero_mul]
    exact ⟨add_left_cancel (a.symm.trans (add_zero _).symm),
      add_left_cancel (b.symm.trans (add_zero _).symm)⟩
  | succ n ih =>
    rw [pow_succ,A.mul,hz,map_pow,map_pow,l,m,one_pow,one_mul,mul_one,one_mul,
      ih.1,ih.2,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact ⟨add_comm _ _,rfl⟩

end Plane

private theorem odd_cast_zero (prime : PrimeField k) (odd : (2 : k) ≠ 0) :
    ∃ n : ℕ, Odd n ∧ (n : k) = 0 := by
  obtain ⟨j,h⟩ := prime (-(2 : k)⁻¹)
  refine ⟨2*j+1,⟨j,rfl⟩,?_⟩
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,h,mul_neg,
    mul_inv_cancel₀ odd,neg_add_cancel]

namespace Record
variable (M : Record A η z x G)

/-- This reverse inclusion excludes adding arbitrary fields to the old
quotient. The forward inclusion is already part of the record. -/
def Generated : Prop :=
  ∀ g, A.l g = 1 → A.m g = 1 → A.b g = 0 → η g = 1 → z g = 0 → M.ρ g = 1

theorem old_odd (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (gen : M.Generated) (level : A.OddLevel η) (hz : A.Closed z)
    {u : Γ} (hu : u ∈ A.residual.rangeRestrict.ker) :
    ∃ n : ℕ, Odd n ∧ M.ρ (u ^ n) = 1 := by
  obtain ⟨l,m⟩ := Plane.residual_kernel hu
  obtain ⟨n,hn,e⟩ := level u l m
  obtain ⟨p,hp,zero⟩ := odd_cast_zero prime odd
  refine ⟨n*p,hn.mul hp,?_⟩
  obtain ⟨b,s⟩ := Plane.additive_powers hz l m (n*p)
  rw [Nat.cast_mul,zero,mul_zero,zero_mul] at b s
  exact gen _ (by rw [map_pow,l,one_pow]) (by rw [map_pow,m,one_pow]) b
    (by rw [map_pow,pow_mul,e,one_pow]) s

def FixedQuadratics : Prop :=
  ∀ (D : Type) [Group D] (_ : ∀ d : D, d ^ 2 = 1) (χ : M.Q →* D),
    ∃ ψ : A.residual.range →* D, ψ.comp A.residual.rangeRestrict = χ.comp M.π

/-- All the quadratic characters descend to one and the same diagonal
image. This holds for every test on every admissible cyclotomic level. -/
theorem fixed_quadratic [Finite k] (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (gen : M.Generated) (level : A.OddLevel η) (hz : A.Closed z) : M.FixedQuadratics := by
  intro D _ order χ
  obtain ⟨ψ,fac⟩ := M.quadratic odd D order χ
  have ker : A.residual.rangeRestrict.ker ≤ (χ.comp M.π).ker := by
    intro u hu
    obtain ⟨n,⟨a,ha⟩,e⟩ := M.old_odd prime odd gen level hz hu
    have h : M.old.rangeRestrict (M.π (u ^ n)) = 1 := Subtype.ext e
    have f : (χ.comp M.π) (u ^ n) = 1 := by
      rw [MonoidHom.comp_apply,← fac,MonoidHom.comp_apply,h,map_one]
    rw [map_pow,ha,pow_succ,pow_mul,order,one_pow,one_mul] at f
    exact MonoidHom.mem_ker.mpr f
  refine ⟨A.residual.rangeRestrict.liftOfSurjective
    A.residual.rangeRestrict_surjective ⟨χ.comp M.π,ker⟩,?_⟩
  exact MonoidHom.liftOfRightInverse_comp _ _ _ _

end Record

namespace Process

variable {Ω H R : Type*} [Fintype Ω] [AddCommGroup R] [Module k R]
  (B : Process Ω H Γ) (μ : Law Ω) {N : Γ → Filter Γ}

/-- This version of the conditional estimate permits the use of a
single fixed field for the quadratic subextensions. The old quotient
may still vary. -/
def FixedInputs (X : Classes A R) (N : Γ → Filter Γ) (m : ℕ) (ε : ℚ) : Prop :=
  ∀ t < m, ∀ a, B.good t a → B.ok t a →
    ∃ (G C : Type) (_ : Group G) (_ : Finite G) (_ : CommGroup C)
      (ρ : Γ →* G) (η : Γ →* C) (inertia : Γ → Prop) (degree : ℕ),
      Nat.card G * Nat.card k ≤ degree ∧ LC₁ N ρ ∧
      A.Determinant η ∧ A.Cyclotomic η (X.rep X.z) ∧ A.OddLevel η ∧
      (∀ b, B.seen t b = B.seen t a → A.Width η (B.fr t b)) ∧
      ∀ r, r ∉ X.line → B.stays (X.rep r) t a →
        ∃ M : Record A η (X.rep X.z) (X.rep r) G, M.ρ = ρ ∧
          (∀ u, inertia u → ρ u = 1 ∧ X.rep r u = 0) ∧ M.Generated ∧
          (M.FixedQuadratics → B.ComparisonOn μ M N inertia degree ε t a)

variable {X : Classes A R} {m : ℕ} {ε : ℚ}

theorem specific_of_fixed [Finite k] (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (h : B.FixedInputs μ X N m ε) : B.Specific μ X N m ε := by
  intro t ht a good ok
  obtain ⟨G,C,gr,fin,cg,ρ,η,inertia,d,bound,hρ,det,cyc,level,width,tests⟩ :=
    h t ht a good ok
  refine ⟨G,C,gr,fin,cg,ρ,η,inertia,d,bound,hρ,det,cyc,width,?_⟩
  intro r out prev
  obtain ⟨M,e,support,gen,cmp⟩ := tests r out prev
  exact ⟨M,e,support,cmp (M.fixed_quadratic prime odd gen level (X.closed X.z))⟩

theorem fixed_estimates [Fintype k] (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (lc : ∀ r, LC₁ N (X.rep r)) (h : B.FixedInputs μ X N m ε) :
    B.Estimates X μ m ε :=
  B.specific_estimates μ odd lc (B.specific_of_fixed μ prime odd h)

end Process
end Selmer.Line

#print axioms Selmer.Line.Plane.oddLevel_of_det
#print axioms Selmer.Line.Record.old_odd
#print axioms Selmer.Line.Record.fixed_quadratic
#print axioms Selmer.Line.Process.fixed_estimates
