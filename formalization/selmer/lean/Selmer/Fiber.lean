import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Rat

/-!
# The finite-group conditional localization probability

A finite group acts linearly on V. A family of crossed homomorphisms
is jointly onto on the action kernel. The abelian readings are encoded
by an arbitrary homomorphism χ to a commutative group. Conditioning can
depend on both the linear action and χ, and the local projection can vary
with the linear action. We compare the fibers by actual permutations.
-/

set_option autoImplicit false
noncomputable section

namespace Selmer.Fiber
open scoped Classical

variable {G A K V ι : Type*} [Group G] [CommGroup A] [Field K]
  [AddCommGroup V] [Module K V]

structure Test (G A K V ι : Type*) [Group G] [CommGroup A] [Field K]
    [AddCommGroup V] [Module K V] where
  ρ : G →* (V ≃ₗ[K] V)
  χ : G →* A
  x : G → ι → V
  cocycle : ∀ g h i, x (g * h) i = x g i + ρ g (x h i)
  project : (V ≃ₗ[K] V) → V →ₗ[K] K
  accept : (V ≃ₗ[K] V) → A → Prop

def bracket (s u : G) := s * u * s⁻¹ * u⁻¹

namespace Test
variable (T : Test G A K V ι)

/-- On the action kernel the commutator with a lift of -I scales
the cocycle by -2 and kills every abelian reading. -/
theorem minus_two (s : G) (neg : ∀ v : V, T.ρ s v = -v)
    (u : G) (hu : T.ρ u = 1) :
    T.ρ (bracket s u) = 1 ∧ T.χ (bracket s u) = 1 ∧
    ∀ i, T.x (bracket s u) i = -(T.x u i + T.x u i) := by
  have hρ : T.ρ (bracket s u) = 1 := by
    simp [bracket, hu]
  refine ⟨hρ,by simp [bracket,mul_comm,mul_left_comm,mul_assoc],?_⟩
  intro i
  have h := T.cocycle (bracket s u) (u * s) i
  have swap : bracket s u * (u * s) = s * u := by simp [bracket,mul_assoc]
  rw [swap, T.cocycle, T.cocycle, hρ, hu, neg] at h
  change T.x s i + -T.x u i = T.x (bracket s u) i + (T.x u i + T.x s i) at h
  rw [eq_sub_iff_add_eq.mpr h.symm, sub_eq_add_neg, neg_add, neg_add]
  simp [add_comm,add_left_comm,add_assoc]

/-- Only surjectivity on the action kernel is assumed. Simultaneous
surjectivity in the kernel of the abelian readings follows. -/
def Joint : Prop := ∀ y : ι → V, ∃ u : G, T.ρ u = 1 ∧ T.x u = y

def Translates : Prop :=
  ∀ y : ι → V, ∃ u : G, T.ρ u = 1 ∧ T.χ u = 1 ∧ T.x u = y

theorem preserve_abelian (joint : T.Joint)
    (s : G) (neg : ∀ v : V, T.ρ s v = -v)
    {t : K} (half : t + t = 1) : T.Translates := by
  intro y
  obtain ⟨u,hρ,hx⟩ := joint (fun i => -(t • y i))
  obtain ⟨hb,hχ,he⟩ := T.minus_two s neg u hρ
  refine ⟨bracket s u,hb,hχ,?_⟩
  funext i
  rw [he,hx]
  change -(-(t • y i) + -(t • y i)) = y i
  rw [← neg_add, neg_neg, ← add_smul, half, one_smul]

/-- Allowed group elements under any conditions on the action and
the abelian readings. -/
abbrev Sample := {g : G // T.accept (T.ρ g) (T.χ g)}

def loc (g : G) (i : ι) : K := T.project (T.ρ g) (T.x g i)

def reading (g : T.Sample) := T.loc g.val

abbrev Level (a : ι → K) := {g : T.Sample // T.reading g = a}

def Onto : Prop :=
  ∀ M a, T.accept M a → Function.Surjective (T.project M)

/-- A choice of one translator per allowed linear action, with both
the action and the abelian readings fixed by its left multiplication. -/
theorem choose_translator (tr : T.Translates) (onto : T.Onto) (d : ι → K) :
    ∃ u : (V ≃ₗ[K] V) → G, ∀ M,
      T.ρ (u M) = 1 ∧ T.χ (u M) = 1 ∧
        ∀ a, T.accept M a → ∀ i, T.project M (T.x (u M) i) = d i := by
  apply Classical.axiomOfChoice (β := fun _ : (V ≃ₗ[K] V) => G)
    (r := fun M u => T.ρ u = 1 ∧ T.χ u = 1 ∧
       ∀ a, T.accept M a → ∀ i, T.project M (T.x u i) = d i)
  intro M
  by_cases h : ∃ a, T.accept M a
  · obtain ⟨a,ha⟩ := h
    choose v hv using fun i => onto M a ha (d i)
    obtain ⟨u,hρ,hχ,hx⟩ := tr v
    exact ⟨u,hρ,hχ,fun _ _ i => by rw [hx]; exact hv i⟩
  · exact ⟨1,map_one _,map_one _,fun a ha => (h ⟨a,ha⟩).elim⟩

/-- Translation chosen as a function of the linear action. The inverse
uses the same action label as the forward map. -/
def move (u : (V ≃ₗ[K] V) → G) (hρ : ∀ M, T.ρ (u M) = 1)
    (hχ : ∀ M, T.χ (u M) = 1) : Equiv.Perm T.Sample where
  toFun g := ⟨u (T.ρ g.val) * g.val,by
    rw [map_mul,map_mul,hρ,hχ,one_mul,one_mul]
    exact g.property⟩
  invFun g := ⟨(u (T.ρ g.val))⁻¹ * g.val, by
    rw [map_mul,map_mul,map_inv,map_inv,hρ,hχ,inv_one,inv_one,one_mul,one_mul]
    exact g.property⟩
  left_inv g := by
    apply Subtype.ext
    change (u (T.ρ (u (T.ρ g.val) * g.val)))⁻¹ * (u (T.ρ g.val) * g.val) = g.val
    rw [map_mul,hρ,one_mul,inv_mul_cancel_left]
  right_inv g := by
    apply Subtype.ext
    change u (T.ρ ((u (T.ρ g.val))⁻¹ * g.val)) * ((u (T.ρ g.val))⁻¹ * g.val) = g.val
    rw [map_mul,map_inv,hρ,inv_one,one_mul,mul_inv_cancel_left]

theorem shift (tr : T.Translates) (onto : T.Onto) (d : ι → K) :
    ∃ e : Equiv.Perm T.Sample, ∀ g : T.Sample,
      T.ρ (e g).val = T.ρ g.val ∧ T.χ (e g).val = T.χ g.val ∧
        T.reading (e g) = d + T.reading g := by
  obtain ⟨u,hu⟩ := T.choose_translator tr onto d
  refine ⟨T.move u (fun M => (hu M).1) (fun M => (hu M).2.1),?_⟩
  intro g
  let w := u (T.ρ g.val)
  have hρ : T.ρ w = 1 := (hu _).1
  have hχ : T.χ w = 1 := (hu _).2.1
  change T.ρ (w * g.val) = T.ρ g.val ∧ T.χ (w * g.val) = T.χ g.val ∧
    T.loc (w * g.val) = d + T.loc g.val
  refine ⟨by rw [map_mul,hρ,one_mul],by rw [map_mul,hχ,one_mul],?_⟩
  funext i
  rw [Pi.add_apply, loc, loc, map_mul, hρ, one_mul, T.cocycle, hρ, map_add]
  exact congrArg (· + T.project (T.ρ g.val) (T.x g.val i))
    ((hu _).2.2 _ g.property i)

/-- Explicit equivalence of any two simultaneous localization fibers. -/
def fiberEquiv (tr : T.Translates) (onto : T.Onto) (y z : ι → K) :
    T.Level y ≃ T.Level z := by
  let e := (T.shift tr onto (z-y)).choose
  apply Equiv.subtypeEquiv e
  intro g
  have h : T.reading (e g) = z - y + T.reading g :=
    ((T.shift tr onto (z-y)).choose_spec g).2.2
  change T.reading g = y ↔ T.reading (e g) = z
  rw [h]
  exact ⟨fun hg => by rw [hg, sub_add_cancel],
    fun hg => add_left_cancel (hg.trans (sub_add_cancel z y).symm)⟩

/-- A product decomposition of the conditioned sample space.
It also applies when the conditioning event is empty. -/
def product (tr : T.Translates) (onto : T.Onto) (z : ι → K) :
    T.Sample ≃ ((ι → K) × T.Level z) :=
  (Equiv.sigmaFiberEquiv T.reading).symm.trans
    ((Equiv.sigmaCongrRight (fun y => T.fiberEquiv tr onto y z)).trans
      (Equiv.sigmaEquivProd _ _))

section Counting

variable [Fintype G] [Fintype ι] [Fintype K]

theorem count (joint : T.Joint) (s : G) (neg : ∀ v : V, T.ρ s v = -v)
    {t : K} (half : t + t = 1) (onto : T.Onto) (z : ι → K) :
    Fintype.card T.Sample =
      Fintype.card K ^ Fintype.card ι * Fintype.card (T.Level z) := by
  have h := Fintype.card_congr (T.product (T.preserve_abelian joint s neg half) onto z)
  rw [Fintype.card_prod,Fintype.card_fun] at h
  exact h

/-- Exact conditional probability. No independence of the linear action
and the Kummer readings is required. Nonemptiness prevents division by zero. -/
theorem probability (joint : T.Joint) (s : G) (neg : ∀ v : V, T.ρ s v = -v)
    {t : K} (half : t + t = 1) (onto : T.Onto)
    (possible : Nonempty T.Sample) (z : ι → K) :
    (Fintype.card (T.Level z) : ℚ) / Fintype.card T.Sample =
      ((Fintype.card K : ℚ) ^ Fintype.card ι)⁻¹ := by
  have hn : (Fintype.card T.Sample : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk : (Fintype.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (div_eq_iff hn).mpr
  rw [T.count joint s neg half onto z, Nat.cast_mul, Nat.cast_pow,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hk),one_mul]

theorem zero_probability {p h : ℕ}
    (cardK : Fintype.card K = p) (cardι : Fintype.card ι = h)
    (joint : T.Joint) (s : G) (neg : ∀ v : V, T.ρ s v = -v)
    {t : K} (half : t + t = 1) (onto : T.Onto)
    (possible : Nonempty T.Sample) :
    (Fintype.card (T.Level 0) : ℚ) / Fintype.card T.Sample = ((p : ℚ)^h)⁻¹ := by
  rw [T.probability joint s neg half onto possible,cardK,cardι]

end Counting

/-- The intrinsic vanishing test, without a choice of coordinates
on the coinvariant lines. -/
def vanishes (g : G) : Prop := ∀ i, ∃ v : V, T.x g i = T.ρ g v - v

private theorem conjugate_forward {g : G} (h : G) (hg : T.vanishes g) :
    T.vanishes (h * g * h⁻¹) := by
  intro i
  obtain ⟨v,hv⟩ := hg i
  refine ⟨T.ρ h v - T.x h i,?_⟩
  let b := h * g * h⁻¹
  have prod : b * h = h * g := by simp [b,mul_assoc]
  have hx := T.cocycle b h i
  rw [prod,T.cocycle,hv,map_sub] at hx
  have hv' : T.ρ b (T.ρ h v) = T.ρ h (T.ρ g v) := by
    rw [← LinearEquiv.mul_apply,← map_mul,prod,map_mul,LinearEquiv.mul_apply]
  change T.x b i = T.ρ b (T.ρ h v - T.x h i) - (T.ρ h v - T.x h i)
  rw [map_sub,hv',eq_sub_iff_add_eq.mpr hx.symm]
  simp [sub_eq_add_neg,neg_add,add_assoc,add_left_comm,add_comm]

theorem vanishes_conjugate (g h : G) :
    T.vanishes (h * g * h⁻¹) ↔ T.vanishes g := by
  constructor
  · intro hv
    simpa [mul_assoc] using T.conjugate_forward h⁻¹ hv
  · exact T.conjugate_forward h

/-- A choice of coordinates identifying each allowed coinvariant space
with the scalar field. Properness ensures the projection is nonzero. -/
def CoinvariantLines : Prop :=
  ∀ M a, T.accept M a →
    (∀ v, T.project M v = 0 ↔ ∃ z : V, v = M z - z) ∧
    (∃ v : V, ¬ ∃ z : V, v = M z - z)

theorem lines_onto (lines : T.CoinvariantLines) : T.Onto := by
  intro M a ha y
  obtain ⟨ker,v,hv⟩ := lines M a ha
  have hn : T.project M v ≠ 0 := fun hz => hv ((ker v).mp hz)
  refine ⟨(y / T.project M v) • v,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]

theorem reading_zero (lines : T.CoinvariantLines) (g : T.Sample) :
    T.reading g = 0 ↔ T.vanishes g.val := by
  rw [funext_iff]
  exact forall_congr' fun i => (lines _ _ g.property).1 (T.x g.val i)

/-- The actual set used in the Frobenius count. -/
abbrev Success := {g : G // T.accept (T.ρ g) (T.χ g) ∧ T.vanishes g}

def successEquiv (lines : T.CoinvariantLines) : T.Level 0 ≃ T.Success :=
  (Equiv.subtypeEquiv (Equiv.refl T.Sample) (T.reading_zero lines)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun g => T.accept (T.ρ g) (T.χ g)) T.vanishes)

theorem localization_probability [Fintype G] [Fintype K] [Fintype ι] {p h : ℕ}
    (cardK : Fintype.card K = p) (cardι : Fintype.card ι = h)
    (joint : T.Joint) (s : G) (neg : ∀ v : V, T.ρ s v = -v)
    {t : K} (half : t + t = 1) (lines : T.CoinvariantLines)
    (possible : Nonempty T.Sample) :
    (Fintype.card T.Success : ℚ) / Fintype.card T.Sample = ((p : ℚ)^h)⁻¹ := by
  rw [← Fintype.card_congr (T.successEquiv lines)]
  exact T.zero_probability cardK cardι joint s neg half (T.lines_onto lines) possible

end Test
end Selmer.Fiber

#print axioms Selmer.Fiber.Test.minus_two
#print axioms Selmer.Fiber.Test.preserve_abelian
#print axioms Selmer.Fiber.Test.fiberEquiv
#print axioms Selmer.Fiber.Test.count
#print axioms Selmer.Fiber.Test.vanishes_conjugate
#print axioms Selmer.Fiber.Test.localization_probability

