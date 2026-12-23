import MRField.Release.Selmer.Boundary

/-!
# Simultaneous Kummer normalization at the old silent primes

Work in a common quotient recording the original cochain and the Kummer
cocycles. Only the old sites index the correction. The Kummer input is
scalar, with the cyclotomic action globally and independent evaluations
at the chosen inertia elements. The local hypotheses on the old cochain
involve only its action and x. In particular b need not yet be symmetric.

At each new mark only the old action, cochains and Kummer cocycles are
unramified. The new direction ψ can ramify in the common quotient.
The normalized b may change at the new Frobenius elements.
-/

set_option autoImplicit false

namespace Selmer.OldPrimes
open Frobenius Boundary Matrix

variable {R W Γ ι S : Type*} [CommRing R] [Group Γ]

/-- One inertia element detects the restrictions of additive characters
of the local group. -/
def Detects (R : Type*) [CommRing R] {D : Type*} [Group D] (I : Subgroup D) (τ : D) : Prop :=
  ∀ z : D → R, (∀ g h, z (g*h) = z g + z h) → z τ = 0 → ∀ a ∈ I, z a = 0

/-- In a finite quotient it suffices that τ generate tame inertia modulo
a subgroup whose elements have orders invertible in R. -/
theorem detects_of_tame {D : Type*} [Group D] (I : Subgroup D) (τ : D)
    (gen : ∀ a ∈ I, ∃ (n m : ℕ) (h : D), IsUnit (m : R) ∧ h^m = 1 ∧ a = τ^n * h) :
    Detects R I τ := by
  intro z hz hτ a ha
  have one : z 1 = 0 := by simpa only [one_mul, left_eq_add] using hz 1 1
  have powers (g : D) (k : ℕ) : z (g^k) = (k : R) * z g := by
    induction k with
    | zero => rw [pow_zero, one, Nat.cast_zero, zero_mul]
    | succ k ih => rw [pow_succ, hz, ih, Nat.cast_succ, add_mul, one_mul]
  obtain ⟨n,m,h,unit,hm,rfl⟩ := gen a ha
  have hh : z h = 0 := unit.mul_left_cancel (by rw [← powers, hm, one, mul_zero])
  rw [hz, powers, hτ, hh, mul_zero, add_zero]

variable [StarRing R] [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {A : Sites Γ S} {χ : Γ →* R} {old : Finset S}

/-- Scalar arithmetic inputs for the old primes. The values coming from
the prime field are fixed by star. Only evaluations on the specified
inertia elements enter the independence condition. -/
structure Kummer (A : Sites Γ S) (χ : Γ →* R) (old : Finset S) where
  apart : ∀ v : old, v.val ≠ A.q₀ ∧ v.val ≠ A.q₁
  τ : ∀ v : old, A.D v
  inertia : ∀ v : old, τ v ∈ A.inertia v
  detects : ∀ v : old, Detects R (A.inertia v) (τ v)
  κ : old → Γ → R
  cocycle : ∀ v g h, κ v (g*h) = κ v g + χ g * κ v h
  fixed : ∀ v g, star (κ v g) = κ v g
  diagonal : ∀ v, κ v (A.loc v (τ v)) = 1
  off : ∀ v w, v ≠ w → κ v (A.loc w (τ w)) = 0

/-- Local data before normalization. There is no condition on b. -/
def OldData (A : Sites Γ S) (old : Finset S) (c : Cochain f Γ ι) (u : S → ι → W) : Prop :=
  ∀ v : old, (∀ g, c.Primitive (A.loc v g) (u v)) ∧ (∀ g, c.χ (A.loc v g) = 1)

namespace Kummer

section Interpolation

variable (K : Kummer A χ old) (B : old → Matrix ι ι R)

def correction (g : Γ) : Matrix ι ι R := ∑ v, K.κ v g • B v

theorem correction_mul (g h : Γ) :
    K.correction B (g*h) = K.correction B g + χ g • K.correction B h := by
  simp only [correction, K.cocycle, add_smul, mul_smul, Finset.sum_add_distrib,
    Finset.smul_sum]

theorem correction_hermitian (hB : ∀ v, (B v)ᴴ = B v) (g : Γ) :
    (K.correction B g)ᴴ = K.correction B g := by
  simp only [correction, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hB, K.fixed]

theorem correction_at (v : old) : K.correction B (A.loc v (K.τ v)) = B v := by
  rw [correction, Finset.sum_eq_single_of_mem v (Finset.mem_univ v), K.diagonal, one_smul]
  intro w _ h
  rw [K.off w v h, zero_smul]

end Interpolation

variable (c : Cochain f Γ ι) (K : Kummer A c.χ old) (u : S → ι → W)

/-- Read the coefficients from b − u ∪ x on the chosen inertia elements. -/
def coeff (v : old) := c.Z (A.loc v (K.τ v)) (u v)

theorem coeff_hermitian (hs : c.Symmetric) (ho : OldData A old c u) (v : old) :
    (K.coeff c u v)ᴴ = K.coeff c u v :=
  c.Z_hermitian hs ((ho v).2 _) ((ho v).1 _)

/-- Subtract the global cocycle built from an arbitrary array B. -/
def subtract (B : old → Matrix ι ι R) : Cochain f Γ ι :=
  c.normalize (K.correction B) (K.correction_mul B)

/-- Vanishing on inertia forces every coefficient, even without symmetry. -/
theorem split_iff (ho : OldData A old c u) (B : old → Matrix ι ι R) :
    (∀ v : old, A.splitHere (K.subtract c B) u v) ↔ B = K.coeff c u := by
  let b := K.subtract c B
  have atτ (v : old) : b.Z (A.loc v (K.τ v)) (u v) = K.coeff c u v - B v := by
    unfold b subtract
    rw [c.normalize_Z, K.correction_at]
    rfl
  constructor
  · intro h
    funext v
    symm
    apply sub_eq_zero.mp
    rw [← atτ v]
    ext i j
    exact (h v).2.2 i j _ (K.inertia v)
  · intro h v
    obtain ⟨hp,hχ⟩ := ho v
    refine ⟨hp, hχ, fun i j => ?_⟩
    apply K.detects v
    · intro g l
      have he := b.Z_local_cocycle (A.loc v) (u := u v) hp g l
      rw [show b.χ (A.loc v g) = 1 from hχ g, one_smul] at he
      exact congrArg (fun M => M i j) he
    · change b.Z (A.loc v (K.τ v)) (u v) i j = 0
      rw [atτ, h, sub_self, Matrix.zero_apply]

/-- First average an arbitrary cup primitive, then subtract the unique
linear combination of the chosen Kummer cocycles killing old inertia. -/
def prepare {t : R} (half : t + t = 1) : Cochain f Γ ι :=
  K.subtract (c.symmetrize half) (K.coeff (c.symmetrize half) u)

theorem simultaneous {t : R} (half : t + t = 1) (ho : OldData A old c u) :
    let b := K.prepare c u half
    b.L = c.L ∧ b.χ = c.χ ∧ b.x = c.x ∧ b.Symmetric ∧
      ∀ v : old, A.splitHere b u v := by
  have hs := c.symmetrize_symmetric half
  refine ⟨rfl, rfl, rfl, ?_, (K.split_iff (c.symmetrize half) u ho _).mpr rfl⟩
  exact (c.symmetrize half).normalize_symmetric hs _ (K.correction_mul _)
    (K.correction_hermitian _ (K.coeff_hermitian (c.symmetrize half) u hs ho))

/-- Triviality of the old tuple on inertia. This does not constrain ψ. -/
def unramified (v : S) : Prop :=
  ∀ a ∈ A.inertia v, let g := A.loc v a
    c.L g = 1 ∧ c.χ g = 1 ∧ c.x g = 0 ∧ c.b g = 0 ∧ ∀ w, K.κ w g = 0

/-- The corrected primitive remains unramified at each new mark. -/
theorem prepare_unramified {t : R} (half : t + t = 1)
    {v : S} (hin : K.unramified c v) :
    K.unramified (K.prepare c u half) v := by
  intro a ha
  obtain ⟨hL,hχ,hx,hb,hκ⟩ := hin a ha
  refine ⟨hL,hχ,hx,?_,hκ⟩
  ext i j
  simp [prepare, subtract, Cochain.normalize, Cochain.symmetrize, correction, hx, hb, hκ]

end Kummer

section Marks

variable (A : Sites Γ S) (c : Cochain f Γ ι) (u : S → ι → W)

variable [DecidableEq S]

/-- The old local primitives and the data at fixed places are unchanged. -/
noncomputable def extend (v : S) : ι → W :=
  if v = A.q₀ ∨ v = A.q₁ then c.primitive (A.σ v) else u v

/-- Only the old tuple is unramified. The Frobenius primitive works on
the full local group, including inertia. -/
theorem split_mark (v : S) (hv : v = A.q₀ ∨ v = A.q₁)
    (silent : c.Silent (A.σ v)) {K : Kummer A c.χ old} (inert : K.unramified c v)
    (gen : ∀ g, ∃ (n : ℕ) (a : A.D v), a ∈ A.inertia v ∧ g = A.fr v ^ n * a) :
    A.splitHere c (extend A c u) v := by
  unfold Sites.splitHere Sites.corrected
  rw [extend, if_pos hv]
  apply c.local_unramified (A.loc v) (A.inertia v) (A.fr v) gen silent
  intro a ha
  obtain ⟨hL,hχ,hx,hb,_⟩ := inert a ha
  exact ⟨hL,hχ,hx,hb⟩

end Marks

namespace Kummer

variable [DecidableEq S] (c : Cochain f Γ ι) (K : Kummer A c.χ old) (u : S → ι → W)
  {t : R} (half : t + t = 1) (ho : OldData A old c u)
  {d : Direction Γ R} {tr : A.Top R →ₗ[R] R} {k : R}
  (marks : ∀ v, v = A.q₀ ∨ v = A.q₁ → c.Silent (A.σ v) ∧ K.unramified c v)
  (test : ∀ v, v ∈ old ∨ v = A.q₀ ∨ v = A.q₁ → A.generatorTest c d tr k v)
  (fixedPlaces : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ g, d.ψ (A.loc v g) = 0)

include ho marks test fixedPlaces

/-- Assemble the input to the compact support calculation. The scalar
generator tests are independent of the primitive b. -/
theorem conditions :
    A.conditions (K.prepare c u half) d (extend A c u) tr k := by
  intro v
  by_cases hv : v ∈ old
  · obtain ⟨h₀,h₁⟩ := K.apart ⟨v,hv⟩
    have h : ¬(v = A.q₀ ∨ v = A.q₁) := fun p => p.elim h₀ h₁
    refine Or.inr ⟨?_, test v (Or.inl hv)⟩
    unfold Sites.splitHere Sites.corrected
    rw [extend, if_neg h]
    obtain ⟨_,_,_,_,split⟩ := K.simultaneous c u half ho
    exact split ⟨v,hv⟩
  · by_cases hm : v = A.q₀ ∨ v = A.q₁
    · have ht := test v (Or.inr hm)
      obtain ⟨hs,hi⟩ := marks v hm
      exact Or.inr ⟨split_mark A (K.prepare c u half) u v hm hs
        (K.prepare_unramified c u half hi) ht.1, ht⟩
    · obtain ⟨h₀,h₁⟩ := not_or.mp hm
      exact Or.inl ⟨h₀,h₁,fixedPlaces v hv h₀ h₁⟩

/-- The connecting product on the original x is evaluated using the
Frobenius values of the normalized primitive. -/
theorem evaluate [Fintype S] (kills : ∀ a, tr (A.compact c.χ a) = 0) (i j : ι) :
    let b := K.prepare c u half
    tr (A.actual c d (extend A c u) i j) =
      k * (b.value (A.σ A.q₁) i j - b.value (A.σ A.q₀) i j) :=
  Sites.evaluate_canonical (K.conditions c u half ho marks test fixedPlaces) kills
    (marks _ (Or.inl rfl)).1 (marks _ (Or.inr rfl)).1 i j

end Kummer
end Selmer.OldPrimes

#print axioms Selmer.OldPrimes.detects_of_tame
#print axioms Selmer.OldPrimes.Kummer.split_iff
#print axioms Selmer.OldPrimes.Kummer.simultaneous
#print axioms Selmer.OldPrimes.Kummer.prepare_unramified
#print axioms Selmer.OldPrimes.Kummer.conditions
#print axioms Selmer.OldPrimes.Kummer.evaluate
