import ECPoints.QuarticRank

/-!
# A congruence family of quartic fields

Write u=1+715a, v=1+715b, w=1+715c. Intersect the symmetric
quartic of slope 1 with v y = u x - w, in ordered abscissas.
The polynomial below is monic in θ = A² x.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
noncomputable section
namespace ECPoints.Lines
open Polynomial Module

structure Line where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Line
variable (l : Line)
def u : ℤ := 1 + 715*l.a
def v : ℤ := 1 + 715*l.b
def w : ℤ := 1 + 715*l.c
def A : ℤ := l.v^2+l.u*l.v+l.u^2
def B : ℤ := l.v^2-l.u*l.v-l.v*l.w-2*l.u*l.w
def C₀ : ℤ := l.w^2+l.v*l.w-l.v^2
def D₃ : ℤ := 2*l.A*l.B-4*l.v^4
def D₂ : ℤ := l.A^2*(l.B^2+2*l.A*l.C₀)
def D₁ : ℤ := l.A^4*(2*l.B*l.C₀+4*l.v^4)
def D₀ : ℤ := l.A^6*l.C₀^2

theorem residues {p : ℕ} (hp : (715 : ZMod p) = 0) :
    (l.u:ZMod p) = 1 ∧ (l.v:ZMod p) = 1 ∧ (l.w:ZMod p) = 1 ∧ (l.A:ZMod p) = 3 := by
  simp [u,v,w,A,hp]
  ring

theorem reductions {p : ℕ} (hp : (715 : ZMod p) = 0) :
    (l.D₃:ZMod p) = -22 ∧ (l.D₂:ZMod p) = 135 ∧
    (l.D₁:ZMod p) = -162 ∧ (l.D₀:ZMod p) = 729 := by
  obtain ⟨h,k,t,e⟩ := l.residues hp
  simp [D₃,D₂,D₁,D₀,B,C₀,h,k,t,e]
  repeat
    first | constructor | ring1

def poly (R : Type) [CommRing R] : R[X] :=
  X^4 + C (l.D₃:R) * X^3 + C (l.D₂:R) * X^2 + C (l.D₁:R) * X + C (l.D₀:R)

def value {R : Type} [CommRing R] (x : R) :=
  x^4 + l.D₃*x^3 + l.D₂*x^2 + l.D₁*x + l.D₀

def deriv {R : Type} [CommRing R] (x : R) :=
  4*x^3 + 3*l.D₃*x^2 + 2*l.D₂*x + l.D₁

theorem value_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (l.value x) = l.value (f x) := by simp [value]

theorem deriv_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (l.deriv x) = l.deriv (f x) := by simp [deriv,map_ofNat]

theorem monic (R : Type) [CommRing R] [Nontrivial R] : (l.poly R).Monic := by
  unfold poly
  monicity!

theorem degree (R : Type) [CommRing R] [Nontrivial R] : (l.poly R).natDegree = 4 := by
  unfold poly
  compute_degree!

theorem eval {R : Type} [CommRing R] (x : R) : (l.poly R).eval x = l.value x := by
  simp [poly,value]

theorem deriv_eval {R : Type} [CommRing R] (x : R) :
    (l.poly R).derivative.eval x = l.deriv x := by
  simp [poly,deriv,derivative_add,derivative_mul,derivative_pow]
  ring

theorem ae {R : Type} [CommRing R] [Algebra ℚ R] (x : R) :
    aeval x (l.poly ℚ) = l.value x := by
  simp [poly,value]

theorem poly_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (l.poly R).map f = l.poly S := by simp [poly]

private theorem no_root : ∀ x : ZMod 13, x^4 + -22*x^3 + 135*x^2 + -162*x + 729 ≠ 0 := by decide +kernel

private theorem no_pair : ∀ a b : ZMod 13,
    let c := -22-a
    let d := 135-b-a*c
    b*d = 729 → a*d+b*c ≠ -162 := by decide +kernel

local instance p13 : Fact (13 : ℕ).Prime := ⟨by decide⟩
theorem mod13 : Irreducible (l.poly (ZMod 13)) := by
  apply (l.monic _).irreducible_iff_natDegree'.mpr
  constructor
  · intro e
    have h := l.degree (ZMod 13)
    rw [e,natDegree_one] at h
    contradiction
  intro f g hf hg hprod hm
  rw [Finset.mem_Ioc,l.degree] at hm
  have hfg := hf.natDegree_mul hg
  rw [hprod,l.degree] at hfg
  obtain ⟨h₃,h₂,h₁,h₀⟩ := l.reductions (by decide : (715 : ZMod 13) = 0)
  have red (x : ZMod 13) : (l.poly (ZMod 13)).eval x =
      x^4 + -22*x^3 + 135*x^2 + -162*x + 729 := by
    rw [l.eval,value,h₃,h₂,h₁,h₀]
  rcases show g.natDegree = 1 ∨ g.natDegree = 2 by omega with h|h
  · apply no_root (-(g.coeff 0))
    rw [← red,← hprod,eval_mul]
    exact mul_eq_zero_of_right _ (by nth_rw 2 [hg.eq_X_add_C h]; simp)
  · obtain ⟨a,b,rfl⟩ := Example.monic_quad_repr g hg h
    obtain ⟨c,d,rfl⟩ := Example.monic_quad_repr f hf (by omega)
    have t (x : ZMod 13) : (x^2+c*x+d)*(x^2+a*x+b) = x^4 + -22*x^3 + 135*x^2 + -162*x + 729 := by
      rw [← red, ← hprod]
      simp
    have e₀ : b*d = 729 := by simpa [mul_comm] using t 0
    have e₁ := t 1
    have e₂ := t (-1)
    have e₃ := t 2
    have hc : c = -22-a := by
      apply mul_left_cancel₀ (by decide : (6 : ZMod 13) ≠ 0)
      linear_combination e₃ - 3*e₁ - e₂ + 3*e₀
    have hd : d = 135-b-a*c := by
      apply mul_left_cancel₀ (by decide : (2 : ZMod 13) ≠ 0)
      linear_combination e₁ + e₂ - 2*e₀
    have he : a*d+b*c = -162 := by
      apply mul_left_cancel₀ (by decide : (2 : ZMod 13) ≠ 0)
      linear_combination e₁ - e₂ - 2*hc
    subst d
    subst c
    exact no_pair a b e₀ he

theorem irreducible : Irreducible (l.poly ℚ) := by
  have he : Irreducible (l.poly ℤ) := by
    apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 13))
      _ (l.monic _)
    rw [l.poly_map]
    exact l.mod13
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (l.monic ℤ).isPrimitive).mp he
  rwa [l.poly_map] at h

instance factQ : Fact (Irreducible (l.poly ℚ)) := ⟨l.irreducible⟩
abbrev K := AdjoinRoot (l.poly ℚ)

instance cz : CharZero l.K := charZero_of_injective_algebraMap (algebraMap ℚ l.K).injective
instance fin : FiniteDimensional ℚ l.K :=
  FiniteDimensional.of_fintype_basis (AdjoinRoot.powerBasis l.irreducible.ne_zero).basis

def theta : l.K := AdjoinRoot.root (l.poly ℚ)

theorem theta_root : l.value l.theta = 0 := by
  rw [← l.ae,theta,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

theorem degree_four : finrank ℚ l.K = 4 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis l.irreducible.ne_zero),
    AdjoinRoot.powerBasis_dim,l.degree]

end Line
end ECPoints.Lines
#print axioms ECPoints.Lines.Line.degree_four
