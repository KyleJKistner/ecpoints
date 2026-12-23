import MRField.Release.Selmer.Frobenius
import Mathlib.Data.Fintype.BigOperators

/-!
# The compact support subtraction in equation (6)

Cochains below are functions on arbitrary groups. We only use the
inhomogeneous formulas. The local groups may be different at each place
and the localization homomorphisms need not be injections. Applying the
result to continuous cochains requires continuity of the input data.
-/
set_option autoImplicit false
namespace Selmer.Boundary
open Frobenius
variable {R W Γ ι S : Type*} [CommRing R] [StarRing R] [AddCommGroup W]
  [Module R W] [Group Γ] {f : Translation.Form R W}

structure Direction (Γ R : Type*) [Group Γ] [CommRing R] where
  ψ : Γ → R
  add : ∀ g h, ψ (g*h) = ψ g + ψ h

variable (c : Cochain f Γ ι) (d : Direction Γ R)

/-- Action on the constant and infinitesimal coordinates, for the
inverse twist 1 − εψ. -/
def twist (g : Γ) (w : W × W) : W × W :=
  (c.L g w.1, c.L g w.2 - d.ψ g • c.L g w.1)

theorem twist_mul (g h : Γ) (w : W × W) :
    twist c d (g*h) w = twist c d g (twist c d h w) := by
  simp only [twist, map_mul, Module.End.mul_apply, d.add, add_smul, map_sub, map_smul]
  congr 1
  abel

/-- The actual differential of the constant lift of a global class. -/
def dx (i : ι) (g h : Γ) : W × W :=
  twist c d g (c.x h i,0) - (c.x (g*h) i,0) + (c.x g i,0)

/-- Contribution of the minus sign on the local differential in (A.1).
The other two terms res c and ι u are constant through this deformation. -/
def minusDh (w : W) (g : Γ) : W × W := (w,0) - twist c d g (w,0)

theorem dx_exact (i : ι) (g h : Γ) :
    dx c d i g h = (0, - (d.ψ g • c.L g (c.x h i))) := by
  ext <;> simp [dx, twist, c.x_mul]

theorem minusDh_exact (w : W) (g : Γ) :
    minusDh c d w g = (w - c.L g w, d.ψ g • c.L g w) := by
  simp [minusDh, twist]

/-- Differential in degree two with scalar action χ. -/
def d₂ (χ : Γ →* R) (a : Γ → Γ → R) (g h k : Γ) : R :=
  χ g * a h k - a (g*h) k + a g (h*k) - a g h

/-- ψ ∪ b in the trivialization of the scalar coefficient. -/
def cap (i j : ι) (g h : Γ) := d.ψ g * (c.χ g * c.b h i j)

theorem global_subtraction (i j : ι) (g h k : Γ) :
    f.pair (dx c d i g h).2 (c.L (g*h) (c.x k j)) =
      d₂ c.χ (cap c d i j) g h k := by
  rw [dx_exact]
  simp only [d₂, cap, d.add, c.b_mul, map_mul, Module.End.mul_apply,
    ← neg_smul, f.smul, c.sim]
  ring

/-- Ψ cup the corrected primitive. At a silent place take w = uᵢ. -/
def edge (d : Direction Γ R) (χ : Γ →* R) (z : Γ → R) (g h : Γ) :=
  d.ψ g * (χ g * z h)

theorem local_subtraction (u : ι → W) (i j : ι) (g h : Γ) :
    f.pair (minusDh c d (u i) g).2 (c.L g (c.x h j)) - cap c d i j g h =
      - edge d c.χ (fun x => c.Z x u i j) g h := by
  rw [minusDh_exact]
  simp only [cap, edge, Frobenius.Cochain.Z_apply, f.smul, c.sim]
  ring

/-- Site labels, two marked places, local groups with Frobenius and
inertia, and the two comparison maps to global cochains. -/
structure Sites (Γ S : Type*) [Group Γ] where
  D : S → Type
  grp : ∀ v, Group (D v)
  loc : ∀ v, D v →* Γ
  fr : ∀ v, D v
  inertia : ∀ v, Subgroup (D v)
  q₀ : S
  q₁ : S
  distinct : q₀ ≠ q₁

attribute [instance] Sites.grp

namespace Sites
variable (A : Sites Γ S)

abbrev Local (R : Type*) := ∀ v, A.D v → A.D v → R
abbrev Top (R : Type*) := (Γ → Γ → Γ → R) × A.Local R

def restrict₂ (a : Γ → Γ → R) : A.Local R :=
  fun v g h => a (A.loc v g) (A.loc v h)

def compact (χ : Γ →* R) (a : Γ → Γ → R) : A.Top R :=
  (d₂ χ a, A.restrict₂ a)

/-- The degree (2,1) product (A.3) on the varying terms of the
connecting representative. Its degree-two positive component vanishes. -/
def actual (u : S → ι → W) (i j : ι) : A.Top R :=
  (fun g h k => f.pair (dx c d i g h).2 (c.L (g*h) (c.x k j)),
   fun v g h => f.pair (minusDh c d (u v i) (A.loc v g)).2
     (c.L (A.loc v g) (c.x (A.loc v h) j)))

def atLocal (v : S) : Direction (A.D v) R where
  ψ g := d.ψ (A.loc v g)
  add g h := by rw [map_mul, d.add]

def localCups (z : ∀ v, A.D v → R) : A.Local R :=
  fun v => edge (A.atLocal d v) (c.χ.comp (A.loc v)) (z v)

def corrected (u : S → ι → W) (i j : ι) (v : S) (g : A.D v) :=
  c.Z (A.loc v g) (u v) i j

theorem exact_remainder (u : S → ι → W) (i j : ι) :
    A.actual c d u i j - A.compact c.χ (cap c d i j) =
      (0, - A.localCups c d (A.corrected c u i j)) := by
  apply Prod.ext
  · funext g h k
    exact sub_eq_zero.mpr (global_subtraction c d i j g h k)
  · funext v g h
    exact local_subtraction c d (u v) i j (A.loc v g) (A.loc v h)

omit [StarRing R] in
/-- In a finite local quotient the Frobenius generates modulo inertia.
Two additive functions vanishing on inertia which agree at Frobenius
are identical. No generator hypothesis on a profinite group is needed. -/
theorem determined {D : Type*} [Group D] (I : Subgroup D) (F : D)
    (generate : ∀ g : D, ∃ (n : ℕ) (a : D), a ∈ I ∧ g = F^n * a)
    (z y : D → R) (hz : ∀ a b, z (a*b) = z a + z b)
    (hy : ∀ a b, y (a*b) = y a + y b)
    (zi : ∀ a ∈ I, z a = 0) (yi : ∀ a ∈ I, y a = 0) (h : z F = y F) :
    z = y := by
  have powers (n : ℕ) : z (F^n) = y (F^n) := by
    induction n with
    | zero => rw [pow_zero, zi 1 I.one_mem, yi 1 I.one_mem]
    | succ n ih => rw [pow_succ, hz, hy, ih, h]
  funext g
  obtain ⟨n,a,ha,rfl⟩ := generate g
  rw [hz, hy, powers, zi _ ha, yi _ ha]

variable [DecidableEq S]

def atPlace (v : S) (b : A.D v → A.D v → R) : A.Top R := (0, Pi.single v b)

/-- A single normalized scalar test, independent of x, b, i and j.
The signs specify how the two local reciprocity maps read ψ. -/
def weight (k : R) (v : S) := if v = A.q₀ then k else if v = A.q₁ then -k else 0

def splitHere (u : S → ι → W) (v : S) : Prop :=
  (∀ g, c.Primitive (A.loc v g) (u v)) ∧
  (∀ g, c.χ (A.loc v g) = 1) ∧
  (∀ i j g, g ∈ A.inertia v → A.corrected c u i j v g = 0)

def generatorTest (tr : A.Top R →ₗ[R] R) (k : R) (v : S) : Prop :=
  (∀ g, ∃ (n : ℕ) (a : A.D v), a ∈ A.inertia v ∧ g = A.fr v ^ n * a) ∧
  ∃ y : A.D v → R, (∀ g h, y (g*h) = y g + y h) ∧
    (∀ g ∈ A.inertia v, y g = 0) ∧ y (A.fr v) = 1 ∧
    tr (A.atPlace v (edge (A.atLocal d v) (c.χ.comp (A.loc v)) y)) = A.weight k v

/-- At fixed places ψ is locally zero. At silent places the only
arithmetic trace input is evaluation on one scalar generator. -/
def conditions (u : S → ι → W) (tr : A.Top R →ₗ[R] R) (k : R) : Prop :=
  ∀ v, (v ≠ A.q₀ ∧ v ≠ A.q₁ ∧ ∀ g, d.ψ (A.loc v g) = 0) ∨
    (A.splitHere c u v ∧ A.generatorTest c d tr k v)

omit [StarRing R] in
theorem atPlace_smul (v : S) (a : R) (b : A.D v → A.D v → R) :
    A.atPlace v (a • b) = a • A.atPlace v b := by
  apply Prod.ext
  · exact (smul_zero a).symm
  · change Pi.single v (a • b) = a • (Pi.single v b : A.Local R)
    funext w
    by_cases h : w = v
    · subst w; simp
    · simp [h]

variable {A c d} {tr : A.Top R →ₗ[R] R} {k : R} {u : S → ι → W}

theorem local_value (h : A.conditions c d u tr k) (i j : ι) (v : S) :
    tr (A.atPlace v (A.localCups c d (A.corrected c u i j) v)) =
      A.weight k v * A.corrected c u i j v (A.fr v) := by
  rcases h v with ⟨h₀,h₁,hv⟩ | ⟨⟨hp,hχ,hi⟩,gen,y,hy,yi,yf,ht⟩
  · have hz : A.localCups c d (A.corrected c u i j) v = 0 := by
      funext g l
      simp [localCups, edge, atLocal, hv]
    rw [hz]
    have hzero : A.atPlace v (0 : A.D v → A.D v → R) = 0 := by simp [atPlace]
    rw [hzero,map_zero,weight,if_neg h₀,if_neg h₁,zero_mul]
  · let z := A.corrected c u i j v
    have hz : ∀ g l, z (g*l) = z g + z l := by
      intro g l
      have e := c.Z_local_cocycle (A.loc v) hp g l
      rw [hχ, one_smul] at e
      exact congrArg (fun M => M i j) e
    let a := z (A.fr v)
    have za : z = fun g => a * y g := by
      exact determined (A.inertia v) (A.fr v) gen _ _ hz
        (fun g l => by rw [hy,mul_add]) (hi i j)
        (fun g hg => by rw [yi g hg,mul_zero]) (by rw [yf, mul_one])
    have he : A.localCups c d (A.corrected c u i j) v =
        a • edge (A.atLocal d v) (c.χ.comp (A.loc v)) y := by
      funext g l
      change d.ψ (A.loc v g) * (c.χ (A.loc v g) * z l) =
        a * (d.ψ (A.loc v g) * (c.χ (A.loc v g) * y l))
      rw [za]
      ring
    rw [he, atPlace_smul, map_smul, ht, smul_eq_mul, mul_comm]

variable [Fintype S]

omit [StarRing R] in
theorem decompose (A : Sites Γ S) (b : A.Local R) :
    ((0,b) : A.Top R) = ∑ v, A.atPlace v (b v) := by
  apply Prod.ext
  · simp only [Prod.fst_sum,atPlace,Finset.sum_const_zero]
  · simp only [Prod.snd_sum, atPlace]
    funext v
    rw [Finset.sum_apply, Finset.sum_eq_single v]
    · simp
    · intro w _ h
      simp [Ne.symm h]
    · simp

/-- Normalized local evaluation for the entire unprojected connecting
product. The common scalar has the sign convention in weight. -/
theorem evaluate (h : A.conditions c d u tr k)
    (kills : ∀ a, tr (A.compact c.χ a) = 0) (i j : ι) :
    tr (A.actual c d u i j) =
      k * (A.corrected c u i j A.q₁ (A.fr A.q₁) - A.corrected c u i j A.q₀ (A.fr A.q₀)) := by
  have hs := congrArg tr (A.exact_remainder c d u i j)
  rw [map_sub,kills,sub_zero,show (0,- A.localCups c d (A.corrected c u i j)) =
    - ((0, A.localCups c d (A.corrected c u i j)) : A.Top R) by simp, map_neg,
    A.decompose, map_sum] at hs
  rw [hs]
  simp_rw [local_value h]
  have aux (v : S) : A.weight k v =
      (if v = A.q₀ then k else 0) - (if v = A.q₁ then k else 0) := by
    by_cases hv : v = A.q₀
    · subst v; simp [weight, A.distinct]
    · by_cases hw : v = A.q₁ <;> simp [weight, hv, hw, Ne.symm A.distinct]
  simp_rw [aux,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib]
  simp
  ring

def σ (A : Sites Γ S) (v : S) := A.loc v (A.fr v)

omit [Fintype S] in
theorem at_mark (h : A.conditions c d u tr k)
    (v : S) (hv : v = A.q₀ ∨ v = A.q₁) (silent : c.Silent (A.σ v)) :
    c.Z (A.σ v) (u v) = c.value (A.σ v) := by
  rcases h v with ⟨h₀,h₁,_⟩ | ⟨⟨hp,_,_⟩,_⟩
  · exact (hv.elim h₀ h₁).elim
  · exact c.Z_independent silent.1 (hp _) (c.primitive_spec silent)

theorem evaluate_canonical (h : A.conditions c d u tr k)
    (kills : ∀ a, tr (A.compact c.χ a) = 0)
    (s₀ : c.Silent (A.σ A.q₀)) (s₁ : c.Silent (A.σ A.q₁)) (i j : ι) :
    tr (A.actual c d u i j) =
      k * (c.value (A.σ A.q₁) i j - c.value (A.σ A.q₀) i j) := by
  rw [evaluate h kills]
  unfold corrected
  change k * (c.Z (A.σ A.q₁) (u A.q₁) i j - c.Z (A.σ A.q₀) (u A.q₀) i j) = _
  rw [at_mark h _ (Or.inr rfl) s₁, at_mark h _ (Or.inl rfl) s₀]

end Sites
end Selmer.Boundary
#print axioms Selmer.Boundary.Sites.exact_remainder
#print axioms Selmer.Boundary.Sites.evaluate_canonical
