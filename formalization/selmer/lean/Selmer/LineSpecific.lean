import Selmer.LineConclusion

/-!
# Comparison on just the field of a single surviving class

The new kernel embeds in the additive coefficient group. At odd
characteristic its squaring map is onto. Thus every quadratic character
of the test field already comes from the old image. The comparison can
take this fact as an input. It need not concern unrelated fields having
the same degree bound and ramification support.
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

/-- Recording the cocycle adds one additive coordinate in the kernel. -/
theorem kernel_injective :
    Function.Injective (fun g : M.old.ker => M.value g.val) := by
  intro g h e
  apply Subtype.ext
  apply M.injection
  exact Prod.ext ((MonoidHom.mem_ker.mp g.property).trans
    (MonoidHom.mem_ker.mp h.property).symm) e

theorem kernel_square (g : M.old.ker) :
    M.value ((g ^ 2 : M.old.ker).val) = 2 * M.value g.val := by
  change M.value (g.val ^ 2) = _
  have h : M.old g.val = 1 := MonoidHom.mem_ker.mp g.property
  generalize g.val = u at h ⊢
  obtain ⟨s,rfl⟩ := M.onto u
  change M.ρ s = 1 at h
  have trivial := M.right s 1 (h.trans (map_one M.ρ).symm)
  rw [map_one] at trivial
  rw [pow_two,← map_mul]
  change x (s*s) = 2 * x s
  rw [M.closed,trivial,one_mul,two_mul]

theorem square_surjective [Finite k] (odd : (2 : k) ≠ 0) :
    Function.Surjective (fun g : M.old.ker => g ^ 2) := by
  letI : Finite M.old.ker := Finite.of_injective _ M.kernel_injective
  apply Finite.surjective_of_injective
  intro g h e
  have t := congrArg (fun u : M.old.ker => M.value u.val) e
  change M.value ((g ^ 2 : M.old.ker).val) = M.value ((h ^ 2 : M.old.ker).val) at t
  rw [M.kernel_square,M.kernel_square] at t
  exact M.kernel_injective (mul_left_cancel₀ odd t)

/-- The old map may have a proper image in its stated codomain. -/
def OldQuadratics : Prop :=
  ∀ (D : Type) [Group D] (_ : ∀ d : D, d ^ 2 = 1) (χ : M.Q →* D),
    ∃ ψ : M.old.range →* D, ψ.comp M.old.rangeRestrict = χ

theorem quadratic [Finite k] (odd : (2 : k) ≠ 0) : M.OldQuadratics := by
  intro D _ order χ
  have ker : M.old.rangeRestrict.ker ≤ χ.ker := by
    intro u hu
    have h : u ∈ M.old.ker := MonoidHom.mem_ker.mpr
      (congrArg Subtype.val (MonoidHom.mem_ker.mp hu))
    obtain ⟨g,hg⟩ := M.square_surjective odd ⟨u,h⟩
    have eq : g.val ^ 2 = u := congrArg Subtype.val hg
    exact MonoidHom.mem_ker.mpr (by rw [← eq,map_pow,order])
  refine ⟨M.old.rangeRestrict.liftOfSurjective
    M.old.rangeRestrict_surjective ⟨χ,ker⟩,?_⟩
  exact MonoidHom.liftOfRightInverse_comp _ _ _ _

end Record

namespace Process

variable {Ω H R : Type*} [Fintype Ω] [AddCommGroup R] [Module k R]
  (B : Process Ω H Γ) (μ : Law Ω) {N : Γ → Filter Γ}

/-- The arithmetic estimate may use all of the restrictions proved
below, including the entire fixed collection of quadratic subfields.
Its test events are class events in this particular quotient. -/
def ComparisonOn (M : Record A η z x G) (N : Γ → Filter Γ) (inertia : Γ → Prop)
    (d : ℕ) (ε : ℚ) (i : ℕ) (a : Ω) : Prop :=
  ∀ [Fintype M.Q], Function.Surjective M.π →
    Nat.card M.Q ≤ d → LC₁ N M.π → (∀ u, inertia u → M.π u = 1) →
    M.OldQuadratics →
    ∀ T : M.Q → Prop, (∀ g, M.plane.Width M.character g →
      ∀ s : M.Q, T (s*g*s⁻¹) ↔ T g) →
      μ.mass (fun b => B.seen i b = B.seen i a ∧ T (M.π (B.fr i b))) ≤
        ((card {g : M.plane.Samples M.character // T g.val} : ℚ) /
          card (M.plane.Samples M.character) + ε) *
          μ.mass (fun b => B.seen i b = B.seen i a)

/-- The old quotient, inertia set and level are chosen once for each
history. A comparison is needed only for surviving nonprotected classes. -/
def Specific (X : Classes A R) (N : Γ → Filter Γ) (m : ℕ) (ε : ℚ) : Prop :=
  ∀ t < m, ∀ a, B.good t a → B.ok t a →
    ∃ (G C : Type) (_ : Group G) (_ : Finite G) (_ : CommGroup C)
      (ρ : Γ →* G) (η : Γ →* C) (inertia : Γ → Prop) (degree : ℕ),
      Nat.card G * Nat.card k ≤ degree ∧ LC₁ N ρ ∧
      A.Determinant η ∧ A.Cyclotomic η (X.rep X.z) ∧
      (∀ b, B.seen t b = B.seen t a → A.Width η (B.fr t b)) ∧
      ∀ r, r ∉ X.line → B.stays (X.rep r) t a →
        ∃ M : Record A η (X.rep X.z) (X.rep r) G, M.ρ = ρ ∧
          (∀ u, inertia u → ρ u = 1 ∧ X.rep r u = 0) ∧
          B.ComparisonOn μ M N inertia degree ε t a

variable {X : Classes A R} {m : ℕ} {ε : ℚ}

/-- The broader comparison on all quotients implies the restricted one. -/
theorem specific_of_inputs (h : B.Inputs μ X N m ε) : B.Specific μ X N m ε := by
  intro t ht a good ok
  obtain ⟨G,C,gr,fin,cg,ρ,η,inertia,d,eq,bound,hρ,support,det,cyc,width,cmp⟩ :=
    h t ht a good ok
  refine ⟨G,C,gr,fin,cg,ρ,η,inertia,d,bound,hρ,det,cyc,width,?_⟩
  intro r _ _
  let M : Record A η (X.rep X.z) (X.rep r) G :=
    ⟨ρ,fun g h e => (eq g h e).1,fun g h e => (eq g h e).2.1,
      fun g h e => (eq g h e).2.2.1,fun g h e => (eq g h e).2.2.2.1,
      fun g h e => (eq g h e).2.2.2.2,X.closed r⟩
  refine ⟨M,rfl,fun u hu => ⟨(support u hu).1,(support u hu).2 r⟩,?_⟩
  intro _ surj size lc unr _
  exact cmp M.Q M.π surj size lc unr (M.plane.Width M.character) (fun _ => Iff.rfl)

theorem specific_estimates [Fintype k] (odd : (2 : k) ≠ 0)
    (lc : ∀ r, LC₁ N (X.rep r)) (h : B.Specific μ X N m ε) :
    B.Estimates X μ m ε := by
  intro r out t ht a old ok
  obtain ⟨G,C,gr,fin,cg,ρ,η,inertia,d,bound,hρ,det,cyc,width,tests⟩ :=
    h t ht a (fun i hi => (old i hi).1) ok
  obtain ⟨M,rfl,support,cmp⟩ := tests r out old
  letI : Finite M.Q := M.finite
  letI : Fintype M.Q := Fintype.ofFinite _
  refine ⟨M.Q,C,inferInstance,inferInstance,inferInstance,M.plane,M.π,M.character,
    M.value,M.cyclotomic,M.onto,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ => rfl,M.det det,M.cyc cyc,width,?_⟩
  exact cmp M.onto (M.degree.trans bound) (M.continuous hρ (lc r))
    (fun u hu => M.unramified u (support u hu).1 (support u hu).2) (M.quadratic odd)

end Process
end Selmer.Line

#print axioms Selmer.Line.Record.square_surjective
#print axioms Selmer.Line.Record.quadratic
#print axioms Selmer.Line.Process.specific_of_inputs
#print axioms Selmer.Line.Process.specific_estimates
