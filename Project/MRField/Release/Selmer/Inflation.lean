import MRField.Release.Selmer.Trace
import MRField.Release.Selmer.OldPrimes

/-!
# Pulling the scalar trace back to quotient cochains

The full scalar complex T can be the continuous complex. We assume inflation
commutes with the indicated differentials and restrictions. We never use a
comparison of the cohomology of a finite quotient with that of the full
group. Projection to the truncated complex comes *after* inflation.

At every silent place the quotient must retain an unramified additive
character sending Frobenius to one. At old places unramifiedness of ψ then
suffices for vanishing, using a half in R. Only the two new marks need
a local reciprocity value. This value is an input on scalar two-cycles,
independent of x, the cup primitive b and the choice of cochain trace.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Inflation
open Boundary Frobenius OldPrimes

variable {R Γ S : Type*} [CommRing R] [Group Γ] {A : Sites Γ S} {χ : Γ →* R}

/-- Scalar inhomogeneous differential in degree one. -/
def d₁ (χ : Γ →* R) (z : Γ → R) (g h : Γ) : R :=
  χ g * z h - z (g*h) + z g

abbrev LocalOne (A : Sites Γ S) (R : Type*) := ∀ v, A.D v → R

def localD (A : Sites Γ S) (χ : Γ →* R) (z : LocalOne A R) : A.Local R :=
  fun v => d₁ (χ.comp (A.loc v)) (z v)

/-- The finite quotient conditions at one silent place. -/
structure Generator (A : Sites Γ S) (R : Type*) [CommRing R] (v : S) where
  generate : ∀ g, ∃ (n : ℕ) (a : A.D v), a ∈ A.inertia v ∧ g = A.fr v ^ n * a
  y : A.D v → R
  add : ∀ g h, y (g*h) = y g + y h
  inert : ∀ g ∈ A.inertia v, y g = 0
  fr : y (A.fr v) = 1

namespace Generator

variable {v : S} (Y : Generator A R v) (d : Direction (A.D v) R)

/-- A quotient supports the normalized character exactly when every
Frobenius period modulo inertia vanishes in R. -/
theorem nonempty_iff (normal : (A.inertia v).Normal)
    (gen : ∀ g, ∃ (n : ℕ) (a : A.D v), a ∈ A.inertia v ∧ g = A.fr v ^ n * a) :
    Nonempty (Generator A R v) ↔ ∀ n : ℕ, A.fr v ^ n ∈ A.inertia v → (n : R) = 0 := by
  constructor
  · rintro ⟨Y⟩ n hn
    have powers (m : ℕ) : Y.y (A.fr v ^ m) = (m : R) := by
      induction m with
      | zero => rw [pow_zero, Y.inert _ (A.inertia v).one_mem, Nat.cast_zero]
      | succ m ih => rw [pow_succ, Y.add, ih, Y.fr, Nat.cast_succ]
    exact (powers n).symm.trans (Y.inert _ hn)
  · intro period
    have eq (n m : ℕ) (a b : A.D v) (ha : a ∈ A.inertia v) (hb : b ∈ A.inertia v)
        (le : m ≤ n) (h : A.fr v ^ n * a = A.fr v ^ m * b) : (n : R) = m := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [pow_add, mul_assoc] at h
      have ht : A.fr v ^ l = b * a⁻¹ := eq_mul_inv_iff_mul_eq.mpr (mul_left_cancel h)
      have hI : A.fr v ^ l ∈ A.inertia v := by
        rw [ht]
        exact (A.inertia v).mul_mem hb ((A.inertia v).inv_mem ha)
      rw [Nat.cast_add, period l hI, add_zero]
    choose n a ha decomp using fun g => gen g
    have value (g : A.D v) (m : ℕ) (b : A.D v) (hb : b ∈ A.inertia v)
        (h : g = A.fr v ^ m * b) : (n g : R) = m := by
      rcases le_total m (n g) with hm | hm
      · exact eq _ _ _ _ (ha g) hb hm ((decomp g).symm.trans h)
      · exact (eq _ _ _ _ hb (ha g) hm (h.symm.trans (decomp g))).symm
    refine ⟨⟨gen, fun g => n g, ?_, ?_, ?_⟩⟩
    · intro g h
      rw [← Nat.cast_add]
      apply value _ _ _ ((A.inertia v).mul_mem
        (normal.conj_mem' _ (ha g) (A.fr v ^ n h)) (ha h))
      calc
        g * h = (A.fr v ^ n g * a g) * (A.fr v ^ n h * a h) :=
          congrArg₂ (· * ·) (decomp g) (decomp h)
        _ = _ := by simp only [pow_add, mul_assoc, mul_inv_cancel_left]
    · intro g hg
      simpa only [Nat.cast_zero] using value g 0 g hg (by rw [pow_zero, one_mul])
    · simpa only [Nat.cast_one] using value (A.fr v) 1 1 (A.inertia v).one_mem
        (by rw [pow_one, mul_one])

/-- Unramified additive characters are scalar multiples of y. -/
theorem multiple (unram : ∀ g ∈ A.inertia v, d.ψ g = 0) :
    d.ψ = fun g => d.ψ (A.fr v) * Y.y g :=
  Sites.determined _ _ Y.generate _ _ d.add
    (fun g h => by rw [Y.add, mul_add]) unram
    (fun g hg => by rw [Y.inert g hg, mul_zero]) (by rw [Y.fr, mul_one])

/-- The single scalar cup is closed before inflation. -/
theorem edge_closed (hχ : ∀ g, χ (A.loc v g) = 1) :
    d₂ (χ.comp (A.loc v)) (edge d (χ.comp (A.loc v)) Y.y) = 0 := by
  funext g h l
  simp only [d₂, edge, MonoidHom.comp_apply, hχ, Y.add, d.add,
    Pi.zero_apply]
  ring

/-- A primitive on the quotient itself for the cup of two unramified
characters. The minus sign comes from the middle term of d₁. -/
theorem edge_boundary (hχ : ∀ g, χ (A.loc v g) = 1) {t : R} (half : t + t = 1)
    (unram : ∀ g ∈ A.inertia v, d.ψ g = 0) :
    d₁ (χ.comp (A.loc v)) (fun g => -t * d.ψ (A.fr v) * Y.y g ^ 2) =
      edge d (χ.comp (A.loc v)) Y.y := by
  funext g h
  simp only [d₁, edge, MonoidHom.comp_apply, hχ, Y.add, one_mul]
  rw [congrFun (Y.multiple d unram) g]
  conv_rhs => rw [← one_mul (_ * _), ← half]
  ring

variable [DecidableEq S]

/-- Extend the scalar cup at v by zero at all other sites. -/
def supported (χ : Γ →* R) : A.Local R :=
  Pi.single v (edge d (χ.comp (A.loc v)) Y.y)

theorem supported_closed (hχ : ∀ g, χ (A.loc v g) = 1) (w : S) :
    d₂ (χ.comp (A.loc w)) (Y.supported d χ w) = 0 := by
  by_cases hw : w = v
  · subst w
    simpa only [supported, Pi.single_eq_same] using Y.edge_closed d hχ
  · funext g h l
    simp [supported, hw, d₂]

theorem supported_boundary (hχ : ∀ g, χ (A.loc v g) = 1) {t : R} (half : t + t = 1)
    (unram : ∀ g ∈ A.inertia v, d.ψ g = 0) :
    ∃ z, localD A χ z = Y.supported d χ := by
  refine ⟨Pi.single v (fun g => -t * d.ψ (A.fr v) * Y.y g ^ 2), ?_⟩
  funext w
  by_cases hw : w = v
  · subst w
    simpa only [localD, supported, Pi.single_eq_same] using Y.edge_boundary d hχ half unram
  · funext g h
    simp [localD, supported, hw, d₁]

end Generator

variable {C₂ C₃ C₄ U₁ U₂ A₁ A₂ L₃ : Type*}
  [AddCommGroup C₂] [Module R C₂] [AddCommGroup C₃] [Module R C₃]
  [AddCommGroup C₄] [Module R C₄] [AddCommGroup U₁] [Module R U₁]
  [AddCommGroup U₂] [Module R U₂] [AddCommGroup A₁] [Module R A₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup L₃] [Module R L₃]

/-- The scalar part of inflation. The local cochains include both the
unchanged places U and the places A that will be truncated. -/
structure Maps (A : Sites Γ S) (χ : Γ →* R)
    (T : Trace.Scalar R C₂ C₃ C₄ U₁ U₂ A₁ A₂ L₃) where
  g₂ : (Γ → Γ → R) →ₗ[R] C₂
  g₃ : (Γ → Γ → Γ → R) →ₗ[R] C₃
  local₁ : LocalOne A R →ₗ[R] U₁ × A₁
  local₂ : A.Local R →ₗ[R] U₂ × A₂
  global_d : ∀ a, g₃ (d₂ χ a) = T.dC2 (g₂ a)
  restrict : ∀ a, local₂ (A.restrict₂ a) = T.loc2 (g₂ a)
  local_d : ∀ z, local₂ (localD A χ z) = (T.dU (local₁ z).1, T.dA (local₁ z).2)
  closed : ∀ z, (∀ v, d₂ (χ.comp (A.loc v)) (z v) = 0) → T.dL (local₂ z) = 0

namespace Maps

variable {T : Trace.Scalar R C₂ C₃ C₄ U₁ U₂ A₁ A₂ L₃} (I : Maps A χ T)
  {inv : LinearMap.ker T.dL →ₗ[R] R} {τ : C₃ × U₂ × T.ActiveQuot →ₗ[R] R}

/-- The functional on the triples used by the connecting calculation. -/
def tr (τ : C₃ × U₂ × T.ActiveQuot →ₗ[R] R) : A.Top R →ₗ[R] R :=
  τ.comp (T.project3.comp (I.g₃.prodMap I.local₂))

/-- Compatibility on arbitrary compact boundaries, including local terms
at the places where projection forgets degree one. -/
theorem boundary (ht : T.IsTrace inv τ) (a : Γ → Γ → R) (z : LocalOne A R) :
    I.tr τ (d₂ χ a, A.restrict₂ a - localD A χ z) = 0 := by
  change τ (T.project3 (I.g₃ (d₂ χ a), I.local₂ (A.restrict₂ a - localD A χ z))) = 0
  rw [I.global_d, map_sub, I.restrict, I.local_d, ← T.full_d2, T.project_d2]
  exact ht.1 _

theorem kills (ht : T.IsTrace inv τ) (a : Γ → Γ → R) :
    I.tr τ (A.compact χ a) = 0 := by
  have h := I.boundary ht a 0
  have hz : localD A χ (0 : LocalOne A R) = 0 := by
    funext v g l
    simp [localD, d₁]
  rw [hz, sub_zero] at h
  exact h

theorem local_boundary (ht : T.IsTrace inv τ) (z : LocalOne A R) :
    I.tr τ (0, localD A χ z) = 0 := by
  have h := I.boundary ht 0 z
  have hz : d₂ χ 0 = 0 := by funext g l m; simp [d₂]
  have hr : A.restrict₂ (0 : Γ → Γ → R) = 0 := rfl
  rw [hz, hr, zero_sub, show ((0, - localD A χ z) : A.Top R) =
    - ((0, localD A χ z) : A.Top R) by simp, map_neg, neg_eq_zero] at h
  exact h

/-- Normalization (A.2) applied to inflated local cocycles. -/
theorem local_trace (ht : T.IsTrace inv τ) (z : A.Local R)
    (hz : ∀ v, d₂ (χ.comp (A.loc v)) (z v) = 0) :
    I.tr τ (0, z) = inv ⟨I.local₂ z, I.closed z hz⟩ := by
  change τ (T.project3 (I.g₃ 0, I.local₂ z)) = _
  rw [map_zero]
  exact ht.2 ⟨I.local₂ z, I.closed z hz⟩

variable [DecidableEq S] {v : S} {d : Direction Γ R} {k : R}

/-- The local two-cycle on which scalar reciprocity is needed. -/
def edgeCycle (Y : Generator A R v) (d : Direction (A.D v) R) (hχ : ∀ g, χ (A.loc v g) = 1) :
    LinearMap.ker T.dL :=
  ⟨I.local₂ (Y.supported d χ), I.closed _ (Y.supported_closed d hχ)⟩

/-- A single reference character ρ with normalized inertia value suffices
to evaluate *all* additive characters locally. It need not extend globally.
The unramified difference contributes the boundary found above. -/
theorem inv_tame (ht : T.IsTrace inv τ) {t : R} (half : t + t = 1)
    (Y : Generator A R v) (hχ : ∀ g, χ (A.loc v g) = 1)
    (s : A.D v) (detect : Detects R (A.inertia v) s)
    (ρ : Direction (A.D v) R) (norm : ρ.ψ s = 1) (p : Direction (A.D v) R) :
    inv (I.edgeCycle Y p hχ) = p.ψ s * inv (I.edgeCycle Y ρ hχ) := by
  let δ : Direction (A.D v) R :=
    ⟨fun g => p.ψ g - p.ψ s * ρ.ψ g, by
      intro g h
      simp only [p.add, ρ.add, mul_add, add_sub_add_comm]⟩
  have unram := detect δ.ψ δ.add (by simp [δ, norm])
  obtain ⟨z,hz⟩ := Y.supported_boundary δ hχ half unram
  have eq : ((0, localD A χ z) : A.Top R) =
      (0, Y.supported p χ) - p.ψ s • ((0, Y.supported ρ χ) : A.Top R) := by
    rw [hz]
    apply Prod.ext
    · simp
    · funext w g h
      by_cases hw : w = v
      · subst w
        simp [Generator.supported, edge, δ, sub_mul, mul_assoc]
      · simp [Generator.supported, hw]
  have hb := I.local_boundary ht z
  rw [eq, map_sub, map_smul, smul_eq_mul, I.local_trace ht _ (Y.supported_closed p hχ),
    I.local_trace ht _ (Y.supported_closed ρ hχ)] at hb
  exact sub_eq_zero.mp hb

/-- Only the two marks require evaluation of an invariant. The character
χ is locally trivial there by silence and unramifiedness of the old data. -/
def Reciprocity (inv : LinearMap.ker T.dL →ₗ[R] R) (d : Direction Γ R) (k : R) : Prop :=
  ∀ v, v = A.q₀ ∨ v = A.q₁ → ∃ Y : Generator A R v, ∀ hχ,
    inv (I.edgeCycle Y (A.atLocal d v) hχ) = A.weight k v

/-- At the two new marks it suffices to know one local invariant for each
chosen reference character and the corresponding inertia values of ψ. -/
theorem reciprocity_of_tame (ht : T.IsTrace inv τ) {t : R} (half : t + t = 1)
    (marks : ∀ v, v = A.q₀ ∨ v = A.q₁ →
      ∃ (Y : Generator A R v) (s : A.D v) (ρ : Direction (A.D v) R) (r : R),
        s ∈ A.inertia v ∧ Detects R (A.inertia v) s ∧ ρ.ψ s = 1 ∧
        (∀ hχ, inv (I.edgeCycle Y ρ hχ) = r) ∧ d.ψ (A.loc v s) * r = A.weight k v) :
    I.Reciprocity inv d k := by
  intro v hv
  obtain ⟨Y,s,ρ,r,_,detect,norm,localInv,weight⟩ := marks v hv
  refine ⟨Y, fun hχ => ?_⟩
  rw [I.inv_tame ht half Y hχ s detect ρ norm, localInv]
  exact weight

end Maps

namespace Maps

variable {T : Trace.Scalar R C₂ C₃ C₄ U₁ U₂ A₁ A₂ L₃}
  {W ι : Type*} [StarRing R] [AddCommGroup W] [Module R W]
  {f : Translation.Form R W} {c : Cochain f Γ ι} (I : Maps A c.χ T)
  {inv : LinearMap.ker T.dL →ₗ[R] R} {τ : C₃ × U₂ × T.ActiveQuot →ₗ[R] R}
  [DecidableEq S] {v : S} {d : Direction Γ R} {k : R}

theorem generatorTest_mark (ht : T.IsTrace inv τ) (Y : Generator A R v)
    (hχ : ∀ g, c.χ (A.loc v g) = 1)
    (recip : inv (I.edgeCycle Y (A.atLocal d v) hχ) = A.weight k v) :
    A.generatorTest c d (I.tr τ) k v := by
  refine ⟨Y.generate, Y.y, Y.add, Y.inert, Y.fr, ?_⟩
  exact (I.local_trace ht _ (Y.supported_closed (A.atLocal d v) hχ)).trans recip

theorem generatorTest_old (ht : T.IsTrace inv τ) (Y : Generator A R v)
    (hχ : ∀ g, c.χ (A.loc v g) = 1) {t : R} (half : t + t = 1)
    (apart : v ≠ A.q₀ ∧ v ≠ A.q₁)
    (unram : ∀ g ∈ A.inertia v, d.ψ (A.loc v g) = 0) :
    A.generatorTest c d (I.tr τ) k v := by
  refine ⟨Y.generate, Y.y, Y.add, Y.inert, Y.fr, ?_⟩
  change I.tr τ (0, Y.supported (A.atLocal d v) c.χ) = A.weight k v
  obtain ⟨z, hz⟩ := Y.supported_boundary (A.atLocal d v) hχ half unram
  rw [← hz, I.local_boundary ht, Sites.weight, if_neg apart.1, if_neg apart.2]

variable {old : Finset S} (K : Kummer A c.χ old) {u : S → ι → W}
  {t : R} (half : t + t = 1) (ht : T.IsTrace inv τ) (ho : OldData A old c u)
  (marks : ∀ v, v = A.q₀ ∨ v = A.q₁ → c.Silent (A.σ v) ∧ K.unramified c v)
  (gens : ∀ v : old, Nonempty (Generator A R v))
  (unram : ∀ v : old, ∀ g ∈ A.inertia v, d.ψ (A.loc v g) = 0)
  (recip : I.Reciprocity inv d k)

include half ht ho marks gens unram recip

/-- Recover every scalar test in the connecting calculation. -/
theorem tests (v : S) (hv : v ∈ old ∨ v = A.q₀ ∨ v = A.q₁) :
    A.generatorTest c d (I.tr τ) k v := by
  rcases hv with hv | hv
  · obtain ⟨Y⟩ := gens ⟨v,hv⟩
    exact I.generatorTest_old ht Y (ho ⟨v,hv⟩).2 half (K.apart ⟨v,hv⟩) (unram ⟨v,hv⟩)
  · obtain ⟨Y,hY⟩ := recip v hv
    obtain ⟨hs,hi⟩ := marks v hv
    have hχ := (split_mark A c u v hv hs hi Y.generate).2.1
    exact I.generatorTest_mark ht Y hχ (hY hχ)

/-- Evaluation of the original connecting representative with the inflated
trace, using the simultaneously normalized primitive on the right. -/
theorem evaluate [Fintype S]
    (fixed : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ g, d.ψ (A.loc v g) = 0)
    (i j : ι) :
    let b := K.prepare c u half
    I.tr τ (A.actual c d (OldPrimes.extend A c u) i j) =
      k * (b.value (A.σ A.q₁) i j - b.value (A.σ A.q₀) i j) :=
  K.evaluate c u half ho marks (I.tests K half ht ho marks gens unram recip)
    fixed (I.kills ht) i j

end Maps
end Selmer.Inflation

#print axioms Selmer.Inflation.Generator.nonempty_iff
#print axioms Selmer.Inflation.Generator.edge_boundary
#print axioms Selmer.Inflation.Maps.boundary
#print axioms Selmer.Inflation.Maps.kills
#print axioms Selmer.Inflation.Maps.inv_tame
#print axioms Selmer.Inflation.Maps.reciprocity_of_tame
#print axioms Selmer.Inflation.Maps.generatorTest_mark
#print axioms Selmer.Inflation.Maps.generatorTest_old
#print axioms Selmer.Inflation.Maps.tests
#print axioms Selmer.Inflation.Maps.evaluate
