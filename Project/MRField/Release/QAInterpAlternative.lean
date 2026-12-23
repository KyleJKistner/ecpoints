import MRField.Release.QAInterpPanelLocal

/-! The two genuine alternatives in the local input to the missing-corner construction. -/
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
variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P]
    (reserve : bad A p ⊆ s.S)
    {sub : P →ₗ[Coeff.O p t] V} (inj : Function.Injective sub)
    {ρ' : SAV.GK k →* Module.End (Coeff.O p t) P}
variable {Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) P}
  (R : T.Realizes sub ρ' h₀ Z)
variable {G : Type} (τ : G → SAV.GK k) (marks : Marks k)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
local notation "φ" => atVertex G₀ u v side
local notation "W" => fun S => F.corner Y (vertex u v S)

variable (I : Set G)
local notation "O" => QAInterp.vanish (Coeff.O p t) P I
local notation "L" => localPoint (inc.comp sub) τ
include R onT

include same reserve inj apart in
theorem Realizes.option_lower (i : Fin l) (ne : u i ≠ v i)
    (loc : ∀ g, τ g ∈ dec marks (F.prime (Y i (u i))))
    (inertia : ∀ g ∈ I, τ g ∈ Ambient.inertiaRegion (marks.emb (F.prime (Y i (u i)))) k) :
    Z.Options τ i (L (φ ∅)) O := by
  refine ⟨localPoint_sat _ _ _,vanish_sat Z.regular I,fun H hh => ?_⟩
  by_cases hi : i ∈ H
  · rw [ite_eq_left hi]
    exact R.omitted_site onT reserve inj τ marks apart i (u i) I inertia H hh
      (by simp only [vertex,hi,↓reduceIte]; exact ne.symm)
  rw [ite_eq_right hi]
  have sub : (∅ : Finset (Fin l)) ⊂ D :=
    Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,(insert_ne_empty _ _).symm⟩
  exact R.active_site onT same τ marks i (u i) loc H ∅ hh sub
    (by simp [vertex,hi]) (by simp [vertex])

include same reserve inj apart in
theorem Realizes.option_upper (i : Fin l) (ne : u i ≠ v i)
    (loc : ∀ g, τ g ∈ dec marks (F.prime (Y i (v i))))
    (inertia : ∀ g ∈ I, τ g ∈ Ambient.inertiaRegion (marks.emb (F.prime (Y i (v i)))) k) :
    Z.Options τ i O (L (φ {i})) := by
  refine ⟨vanish_sat Z.regular I,localPoint_sat _ _ _,fun H hh => ?_⟩
  by_cases hi : i ∈ H
  · rw [ite_eq_left hi]
    have sub := Finset.ssubset_of_subset_of_ssubset (singleton_subset_iff.mpr hi) hh
    exact R.active_site onT same τ marks i (v i) loc H {i} hh sub
      (by simp [vertex,hi]) (by simp [vertex])
  rw [ite_eq_right hi]
  exact R.omitted_site onT reserve inj τ marks apart i (v i) I inertia H hh
    (by simp only [vertex,hi,↓reduceIte]; exact ne)

include same in
theorem Realizes.unchanged (i : Fin l) (eq : ∀ S ⊂ D, vertex u v S i = u i)
    (loc : ∀ g, τ g ∈ dec marks (F.prime (Y i (u i)))) :
    Z.fixed τ (L (φ ∅)) := by
  have sub : (∅ : Finset (Fin l)) ⊂ D :=
    Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _,(insert_ne_empty _ _).symm⟩
  exact R.fixed onT τ (φ ∅) (fun S hs =>
    option_action same τ marks i (u i) loc S ∅ hs sub (eq S hs) (eq ∅ sub))

include reserve inj apart in
theorem Realizes.unselected (i : Fin l) (a : Fin M) (nu : u i ≠ a) (nv : v i ≠ a)
    (inertia : ∀ g ∈ I, τ g ∈ Ambient.inertiaRegion (marks.emb (F.prime (Y i a))) k) :
    Z.fixed τ O := by
  refine ⟨vanish_sat Z.regular I,fun H hh => ?_⟩
  apply R.omitted_site onT reserve inj τ marks apart i a I inertia H hh
  unfold vertex
  split
  · exact nv
  exact nu

end QAInterp.Cut
#print axioms QAInterp.Cut.Realizes.option_lower
#print axioms QAInterp.Cut.Realizes.option_upper
#print axioms QAInterp.Cut.Realizes.unchanged
#print axioms QAInterp.Cut.Realizes.unselected
