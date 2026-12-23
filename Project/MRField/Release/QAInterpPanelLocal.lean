import MRField.Release.QAInterpLocalFaces

/-! The common and omitted local conditions on panel options at every proper vertex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 6400
namespace QAInterp.Cut
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d q h₀ b₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event}
  {j : Fin l} {ht : t ≤ m}
  {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {side : Bool}
  {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
  {ρ : SAV.GK k →* Module.End (Coeff.O p t) V}
  {z : Finset (Fin l) → SAV.GK k → V} {shift : V}

variable {T : Cut (matrixGrid F j ht Y) u v side ρ z shift j J'}
  {inc : V →ₗ[Coeff.O p t] Trace A p t} (onT : T.OnTrace inc)
  (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
local notation "π" => Coeff.pi p t
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => shifted G₀ u v (actSign p t side) ρ z shift
variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P] (E : ByOption F)
    (reserve : bad A p ⊆ s.S)
    {sub : P →ₗ[Coeff.O p t] V} (inj : Function.Injective sub)
    {ρ' : SAV.GK k →* Module.End (Coeff.O p t) P}
variable {Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) P}
  (R : T.Realizes sub ρ' h₀ Z)
variable {G : Type} (τ : G → SAV.GK k) (marks : Marks k)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
local notation "φ" => atVertex G₀ u v side
local notation "W" => fun S => F.corner Y (vertex u v S)

theorem fixed_action (w : ↥(QAInterp.fixed F)) (loc : ∀ g, τ g ∈ dec marks w.val)
    (S B : Finset (Fin l)) (g : G) : φ S (τ g) = φ B (τ g) :=
  signed_eq side ((G₀).order _) ((G₀).order _) _
    (fixed_eq marks F (W S) (W B) w _ (loc g))

include same in
theorem option_action (i : Fin l) (a : Fin M)
    (loc : ∀ g, τ g ∈ dec marks (F.prime (Y i a)))
    (S B : Finset (Fin l)) (hs : S ⊂ D) (hb : B ⊂ D)
    (as' : vertex u v S i = a) (ab : vertex u v B i = a) (g : G) :
    φ S (τ g) = φ B (τ g) := by
  have he : (W S) i = (W B) i := congrArg (Y i) (as'.trans ab.symm)
  have hg : τ g ∈ dec marks (F.prime ((W S) i)) := by
    change τ g ∈ dec marks (F.prime (Y i (vertex u v S i)))
    rw [as']
    exact loc g
  exact signed_eq side ((G₀).order _) ((G₀).order _) _
    (agree marks _ _ _ (F.local_color he ((same S hs).trans (same B hb).symm)) _ hg)

include R onT

theorem Realizes.fixed_site (w : ↥(QAInterp.fixed F)) (loc : ∀ g, τ g ∈ dec marks w.val) :
    Z.fixed τ (localPoint (inc.comp sub) τ (φ ∅)) :=
  R.fixed onT τ (φ ∅) (fun S _ => fixed_action τ marks w loc S ∅)

include same in
theorem Realizes.active_site (i : Fin l) (a : Fin M)
    (loc : ∀ g, τ g ∈ dec marks (F.prime (Y i a)))
    (S B : Finset (Fin l)) (hs : S ⊂ D) (hb : B ⊂ D)
    (as' : vertex u v S i = a) (ab : vertex u v B i = a) :
    MRChecks.Interpolation.eval π (Z.atSite τ) S ∈ localPoint (inc.comp sub) τ (φ B) :=
  R.local_mem onT τ (φ B) S hs (option_action same τ marks i a loc S B hs hb as' ab)

include inj reserve apart in
theorem Realizes.omitted_site (i : Fin l) (a : Fin M)
    (I : Set G) (inertia : ∀ g ∈ I, τ g ∈ Ambient.inertiaRegion (marks.emb (F.prime (Y i a))) k)
    (S : Finset (Fin l)) (hs : S ⊂ D) (ha : vertex u v S i ≠ a) :
    MRChecks.Interpolation.eval π (Z.atSite τ) S ∈ QAInterp.vanish (Coeff.O p t) P I := by
  apply R.vanish τ inj S hs
  intro g hg
  refine onT.out_zero reserve marks S hs _ (prime_out F (Y i a)) ?_ _ (inertia g hg)
  intro w he
  by_cases hv : w = i
  · subst w
    exact ha (apart i he)
  exact F.distinct _ _ hv he

end QAInterp.Cut
#print axioms QAInterp.Cut.fixed_action
#print axioms QAInterp.Cut.option_action
#print axioms QAInterp.Cut.Realizes.fixed_site
#print axioms QAInterp.Cut.Realizes.active_site
#print axioms QAInterp.Cut.Realizes.omitted_site
