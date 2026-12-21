import Bridge.Power
import Selmer.WidthTwoLabel

/-!
# First nonzero terms at an effective prime

At a character of order p^(a+1) let the inertia label be s = p^j,
0 ≤ j ≤ a. Reduction at precision s+1 detects both coefficients of the
connecting cocycle. The second coefficient is a unit. The ratio of the
first to the second is the residual Frobenius label.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Leading
open Selmer Cyclo WidthTwo PrimePowerSwitch

variable {p a j N : ℕ} [Fact p.Prime]
  {J : Type*} [CommRing J] [StarRing J] [IsDomain J]
  (C : Cyclo.Data J (ZMod p) N) (hN : N = p^(a+1))
  (primitive : IsPrimitiveRoot C.u N) (odd : 3 ≤ p) (hj : j ≤ a)

include odd hj hN in
theorem precision : p^j + 1 ≤ N.totient := by
  have hp := Fact.out (p := p.Prime)
  rw [hN, Nat.totient_prime_pow_succ hp]
  have hs := pow_pos hp.pos j
  calc
    _ ≤ p^j * 2 := by omega
    _ ≤ p^a * (p - 1) := Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hj) (by omega)

include odd hj hN primitive in
theorem vanishes : (p : C.R (p^j+1)) = 0 := by
  have hp := (Nat.irreducible_iff_nat_prime p).mpr Fact.out
  have h := (p_power_zero_iff C hp hN primitive (p^j+1) 1).mpr
    (by simpa using precision hN odd hj)
  simpa using h

private theorem linear_power {R : Type*} [CommRing R] {x t : R} (h : (1+t)*x = 1)
    (ht : t ^ 2 = 0) (b : ℕ) : x^b = 1 - b*t := by
  have he : x = 1-t := by
    calc
      x = (1 - t^2)*x := by rw [ht,sub_zero,one_mul]
      _ = (1-t)*((1+t)*x) := by ring
      _ = 1-t := by rw [h,mul_one]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,ih,he,Nat.cast_succ]
    linear_combination b * ht

include odd hj hN primitive in
theorem inverse_power (b : ℕ) :
    C.fJ (p^j+1) (star C.u ^ (p^j*b)) =
      1 - (b : C.R (p^j+1)) * C.fJ (p^j+1) C.π ^ (p^j) := by
  let m := p^j+1
  have : Nontrivial (C.R m) := by
    refine ⟨1,0,fun h => ?_⟩
    have hx := (C.pow_zero_iff m 0).mp (by rw [pow_zero,h])
    simp [m] at hx
  have : CharP (C.R m) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (vanishes C hN primitive odd hj)
  have hu : C.fJ m C.u ^ (p^j) = 1 + C.fJ m C.π ^ (p^j) := by
    have h : C.fJ m C.u = 1 + C.fJ m C.π := by rw [Data.π,map_sub,map_one]; ring
    rw [h,add_pow_char_pow,one_pow]
  rw [pow_mul,map_pow,map_pow]
  apply linear_power
  · rw [← hu,← mul_pow,← map_mul,C.unitary,map_one,one_pow]
  · rw [← pow_mul,C.pow_zero_iff]
    have hs := pow_pos (Fact.out (p := p.Prime)).pos j
    omega

/-- The value at a group element on the connecting cocycle of x / π^s.
Here y is its ordinary action on x and s*b its character label. -/
def Value (s b : ℕ) (x y : J) (v : ZMod p) : Prop :=
  ∃ z : J, C.π^s * z = star C.u ^ (s*b) * y - x ∧ C.ρ z = v

include odd hj hN primitive in
theorem value_iff (b : ℕ) (x y : J) (h : (p : J) ∣ y - x) (v : ZMod p) :
    Value C (p^j) b x y v ↔ v = -(b : ZMod p) * C.ρ x := by
  let s := p^j
  let d := star C.u ^ (s*b) * y - x
  let w := -(b : J) * x
  have hxy : C.fJ (s+1) y = C.fJ (s+1) x := by
    rw [← sub_eq_zero,← map_sub]
    obtain ⟨u,hu⟩ := h
    rw [hu,map_mul,map_natCast,vanishes C hN primitive odd hj,zero_mul]
  have hz : C.π^(s+1) ∣ d - C.π^s * w := by
    rw [← C.eq]
    unfold d w
    rw [map_sub,map_mul,inverse_power C hN primitive odd hj,hxy,map_mul,map_pow,
      map_mul,map_neg,map_natCast]
    ring
  obtain ⟨u,hu⟩ := hz
  have he : C.π^s * (w + C.π*u) = d := by
    rw [mul_add,← mul_assoc (C.π^s) C.π u,← pow_succ,← hu]
    ring
  have hv : C.ρ (w + C.π*u) = -(b : ZMod p) * C.ρ x := by
    simp [w,C.pi_zero]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (congrArg C.ρ (C.cancel s (hz.trans he.symm))).trans hv
  · rintro rfl
    exact ⟨_, he, hv⟩

/-- Coordinate values at Frobenius and a tame inertia generator, in that order. -/
def Boundary (s b : ℕ) (F T : (Fin 2 → J) → (Fin 2 → J)) (v : Local (ZMod p)) : Prop :=
  ∃ x : Fin 2 → J, Value C s b (x 0) (F x 0) v.1.1 ∧
    Value C s b (x 1) (F x 1) v.1.2 ∧
    Value C s 1 (x 0) (T x 0) v.2.1 ∧
    Value C s 1 (x 1) (T x 1) v.2.2

include odd hj hN primitive in
theorem graph (b : ℕ) (F T : (Fin 2 → J) → (Fin 2 → J))
    (hF : ∀ x i, (p : J) ∣ F x i - x i)
    (hT : ∀ x i, (p : J) ∣ T x i - x i)
    (v : Local (ZMod p)) :
    Boundary C (p^j) b F T v ↔ v ∈ W (b : ZMod p) := by
  have hf (x) (i) (u) := value_iff C hN primitive odd hj b _ _ (hF x i) u
  have ht (x) (i) (u) := value_iff C hN primitive odd hj 1 _ _ (hT x i) u
  simp only [Boundary,hf,ht,Nat.cast_one,neg_one_mul,mem_W,Prod.smul_fst,Prod.smul_snd,
    Prod.ext_iff,smul_eq_mul]
  constructor
  · rintro ⟨x,h₀,h₁,h₂,h₃⟩
    rw [h₀,h₁,h₂,h₃]
    simp
  · rintro ⟨h₀,h₁⟩
    obtain ⟨x,hx⟩ := C.surj (-v.2.1)
    obtain ⟨y,hy⟩ := C.surj (-v.2.2)
    refine ⟨![x,y],?_⟩
    simp [hx,hy,h₀,h₁]

open OAI.NumberTheory.RankCircuits.XL North Gal
open scoped Matrix

section Elliptic
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (q : Nat.Primes)
  {n : ℕ} (M : Coef.Model q.val n)

def transport (g : GQ) : (Fin 2 → M.A) → (Fin 2 → M.A) :=
  ((coefficient (Tate.data E q) M.C M.complete).mapMatrix
    ((Tate.rep E q).rho g)).mulVec

theorem residual (g : GQ) (hg : (Tate.rep E q).bar.rho g = 1)
    (x : Fin 2 → M.A) (i : Fin 2) : (q.val : M.A) ∣ transport E q M g x i - x i := by
  let f := coefficient (Tate.data E q) M.C M.complete
  let A := (Tate.rep E q).rho g
  have ha : PadicInt.toZMod.mapMatrix (A - 1) = 0 := by
    rw [map_sub,map_one,sub_eq_zero]
    exact hg
  have he : f.mapMatrix (A - 1) *ᵥ x = transport E q M g x - x := by
    rw [map_sub,map_one,Matrix.sub_mulVec,Matrix.one_mulVec]
    rfl
  change (q.val : M.A) ∣ (transport E q M g x - x) i
  rw [← he,Matrix.mulVec_apply,dotProduct]
  apply Finset.dvd_sum
  intro k _
  apply dvd_mul_of_dvd_left
  have hd : (q.val : ℤ_[q]) ∣ (A - 1) i k :=
    (Bridge.residue q.val _).mp (congrFun (congrFun ha i) k)
  have hd' := map_dvd f hd
  rw [map_natCast] at hd'
  exact hd'

variable (d r : ℕ) (g τ : GQ)
  (hg : (Tate.rep E q).bar.rho g = 1)
  (hτ : (Tate.rep E q).bar.rho τ = 1)
  (hq : 3 ≤ q.val) (hr : r ≤ d)

def image (b : ℕ) : Set (Local (ZMod q)) :=
  let D := Coef.standard q.val d
  {v | Boundary D.C (q.val^r) b (transport E q D g) (transport E q D τ) v}

include hq hr hg hτ in
theorem effective_graph (b : ℕ) :
    image E q d r g τ b = ↑(W (b : ZMod q)) := by
  let D := Coef.standard q.val d
  ext v
  exact graph D.C rfl D.primitive hq hr b _ _ (residual E q D g hg) (residual E q D τ hτ) v

open Fintype in
include hq hr hg hτ in
theorem graph_average (f : Set (Local (ZMod q)) → ℚ) :
    (∑ b : ZMod (q.val^(d-r+1)), f (image E q d r g τ b.val)) /
      card (ZMod (q.val^(d-r+1))) =
    (∑ t : ZMod q, f ↑(W t)) / card (ZMod q) := by
  have hd : q.val ∣ q.val^(d-r+1) := dvd_pow_self _ (by omega)
  let π := ZMod.castHom hd (ZMod q)
  have e (b : ZMod (q.val^(d-r+1))) : image E q d r g τ b.val = ↑(W (π b)) := by
    rw [effective_graph E q d r g τ hg hτ hq hr]
    congr 2
    exact (by rw [← map_natCast π,ZMod.natCast_zmod_val])
  simp_rw [e]
  exact uniform_reduction π.toAddMonoidHom (ZMod.castHom_surjective hd) (fun t => f ↑(W t))

end Elliptic
end ECPoints.Leading
#print axioms ECPoints.Leading.effective_graph
#print axioms ECPoints.Leading.graph_average
