import Selmer.SpanOmission

/-!
# Omission followed by inflation, with endpoint presentations only

The retained local invariant maps agree on ordinary H². At added places
we use the procyclic quotient for both the scalar trace comparison and
the section of the fibre projection. Frobenius minus one need only be
invertible on the representation at these places. The global classes
are compared after the given pullback, modulo principal coboundaries.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ExcisionTrace.Retain
open Matrix Reduction Filter Boundary Subcomplex ContinuousFibre
open ResidualRows ScalarRealization ScalarRealization.Compact

variable {Γ Λ S T U E V : Type*} [Group Γ] [Group Λ]
  [CommRing E] [AddCommGroup V] [Module E V]
  {A : Sites Γ S} {D : Sites Λ U} {r : Arrow A D}
  {L : Γ →* Module.End E V} {L' : Λ →* Module.End E V}
  {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {N' : Λ → Filter Λ} {O' : ∀ v, D.D v → Filter (D.D v)}
  {e : Retain S T} {F : Diagram A L N O}
  {K : Diagram (e.old A) L N (e.filters A O)} {H : Diagram D L' N' O'}

/-- The intermediate diagram agrees on retained places. At omitted
places we only use the unramified local group and the silent condition. -/
structure Added (e : Retain S T) (F : Diagram A L N O)
    (K : Diagram (e.old A) L N (e.filters A O)) where
  old : ∀ v, F.pos (e.i v) = K.pos v
  zero : ∀ v ∉ Set.range e.i, (F.pos v).u1 = ⊥ ∧ (F.pos v).u2 = ⊥
  pro : ∀ v ∉ Set.range e.i, Procyclic (O v)
  sep : ∀ v ∉ Set.range e.i, ∀ x y, x ≠ y →
    ∃ U ∈ O v x, ∃ V ∈ O v y, Disjoint U V
  invert : ∀ v ∉ Set.range e.i,
    Function.Bijective ((L (A.loc v (A.fr v)) - LinearMap.id) : Module.End E V)

namespace Added
variable (J : Added e F K) (P : r.Fits F H)

include J in
theorem silent : e.Silent F K :=
  Silent.of_procyclic J.old J.pro J.sep J.invert

variable {k : Type*} [Field k] [Finite k] [Fintype T] [Fintype U] {χ : Γ →* k}
  (u : Data (e.old A) χ N (e.filters A O)) (v : Data D (χ.comp r.φ) N' O')
  (C : ∀ a, Conditions (χ.comp (A.loc a)) (O a)) (i : T ↪ U)
  (extra : ∀ w ∉ Set.range i, r.j w ∉ Set.range e.i)
  (matchOld : ∀ a (b : ∀ l, (C l).H2),
    (e.drop A).contribution (e.continuous A N O) u a (C (e.i a)) (b (e.i a)) =
      r.contribution P.continuous v (i a) (C (r.j (i a))) (b (r.j (i a))))

include J extra matchOld in
theorem equal_sum : (e.drop A).EqualSum (O := O) (χ := χ) r u v :=
  (e.drop A).compare_procyclic r (e.continuous A N O) P.continuous u v C i matchOld
    (fun w hw => J.pro _ (extra w hw))


variable [StarRing E] [Algebra k E] [FiniteDimensional k E]
  {f : Translation.Form E V}
  (sim : ∀ g a b, f.pair (L g a) (L g b) = twist E χ g * f.pair a b)

include P sim in
omit [Finite k] [FiniteDimensional k E] [Fintype T] [Fintype U] in
theorem pull_sim (g : Λ) (a b : V) :
    f.pair (L' g a) (L' g b) = twist E (χ.comp r.φ) g * f.pair a b := by
  rw [P.action]
  exact sim _ _ _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Finite E]
  {I : Ideal E} [I.IsMaximal] {t : E} {n : ℕ}
  {P₁ P₂ : Type*} [AddCommGroup P₁] [AddCommGroup P₂] [Module E P₁] [Module E P₂]
  {C₁ : ℕ → Type*} [∀ j, AddCommGroup (C₁ j)] [∀ j, Module E (C₁ j)]
  {C₂ : ℕ → Type*} [∀ j, AddCommGroup (C₂ j)] [∀ j, Module E (C₂ j)]
  {g₁ : K.Y →ₗ[E] C₁ 0} {g₂ : H.Y →ₗ[E] C₂ 0}
  {d₁ : ∀ j, C₁ j →ₗ[E] C₁ (j+1)} {d₂ : ∀ j, C₂ j →ₗ[E] C₂ (j+1)}
  {j₁ : P₁ →ₗ[E] C₁ 0} {j₂ : P₂ →ₗ[E] C₂ 0}
  {M₁ M₂ : Matrix ι ι E}
  {T₁ : Tail.Model K.differential₀ K.differential₁ g₁ d₁ j₁ (Reduction.action M₁)}
  {T₂ : Tail.Model H.differential₀ H.differential₁ g₂ d₂ j₂ (Reduction.action M₂)}
  {h₁ : (ι → E) →ₗ[E] K.X} {h₂ : (ι → E) →ₗ[E] H.X}
  (van : Vanishing χ N)
  (good₁ : ∀ a, (K.pos a).Good f ((twist E χ).comp ((e.old A).loc a)))
  (good₂ : ∀ a, (H.pos a).Good f ((twist E (χ.comp r.φ)).comp (D.loc a)))
  (criterion₁ : ∀ y, g₁ y = 0 ↔ upper (e.old A) L y.val = 0)
  (criterion₂ : ∀ y, g₂ y = 0 ↔ upper D L' y.val = 0)
  (fix : ∀ a, Ideal.Quotient.mk I (star a) = Ideal.Quotient.mk I a)
  (model₁ : Presentation.IsPresentation I t h₁
    ((K.admissible f _ good₁).evaluated (u.descends E) sim K.stable).cups T₁)
  (model₂ : Presentation.IsPresentation I t h₂
    ((H.admissible f _ good₂).evaluated (v.descends E) (pull_sim P sim) H.stable).cups T₂)
  {Z : Type*} [AddCommGroup Z] [Module k Z] {L₀ : Λ →* Module.End k Z}
  (G : Diagram D L₀ N' O') {p : V →+ Z}


include J extra matchOld van criterion₁ criterion₂ fix model₁ model₂ in
set_option maxHeartbeats 1200000 in
/-- Omit, then inflate. Only the old and the enlarged complexes carry
presentations. The trace comparison and the alignment of both fibre
components are consequences of the local data and the last equation on
global residual classes. -/
theorem joined
    (nil : I ^ n = ⊥) (projective : ∀ a, (H.pos a).Terms)
    (ker : ∀ x, p x = 0 ↔ x ∈ I • (⊤ : Submodule E V))
    (act : ∀ g x, p (L' g x) = L₀ g (p x))
    (low : ∀ a, LowTerms p (H.pos a) (G.pos a)) (surj : Function.Surjective p)
    (compare : ∀ a, LocalComparison (G.pos a))
    (eq : ∀ a, ∃ w, Bar.d0 L₀ w = p ∘ ((h₁ (Pi.single a 1)).val.1 ∘ r.φ) -
      p ∘ (h₂ (Pi.single a 1)).val.1) :
    Transfer.Joined I M₁ M₂ := by
  have agree := J.equal_sum P u v C i extra matchOld
  have good := J.silent.good f (twist E χ) good₁ J.zero
  exact J.silent.span.joined_global P sim good van u v agree
    (K.admissible f _ good₁) (H.admissible f _ good₂)
    (u.descends E) (v.descends E) sim (pull_sim P sim)
    (fun _ => rfl) (fun _ => rfl) criterion₁ criterion₂ fix model₁ model₂
    G nil projective ker act low surj compare eq

end Added
end Selmer.ExcisionTrace.Retain

#print axioms Selmer.ExcisionTrace.Retain.Added.equal_sum
#print axioms Selmer.ExcisionTrace.Retain.Added.joined
