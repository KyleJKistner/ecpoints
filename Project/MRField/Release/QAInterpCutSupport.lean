import MRField.Release.QAInterpCutAdjacent

/-! Inertia support and residual local restrictions of the transported coefficient table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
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
  (H : Finset (Fin l))
local notation "π" => Coeff.pi p t
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => shifted G₀ u v (actSign p t side) ρ z shift
variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P] (E : ByOption F)
    (reserve : bad A p ⊆ s.S) (ok : NormalOptions F ht E)
    {sub : P →ₗ[Coeff.O p t] V} (inj : Function.Injective sub)
    (inside : ∀ z : V, Coeff.pi p t ^ b₀ • z ∈ LinearMap.range sub)
    (field : TrivialAt A (p^d) K) (enough : 1+b₀ ≤ d)
    {ρ' : SAV.GK k →* Module.End (Coeff.O p t) P}
    (stable : ∀ g x, sub (ρ' g x) = ρ g (sub x))
local notation "τ" => optionMark F E Y
variable {Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) P}
  (R : T.Realizes sub ρ' h₀ Z)
include onT reserve inj R

theorem Realizes.all_inertia (hh : H ⊂ D) {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (hw : finPlace (Arch.number k) ι ∉ faceSites F Y u v ∅ H)
    (g : GK (Arch.number k)) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    Z.raw ((Arch.group k).symm g) H = 0 :=
  Scaled.cancel sub T.reg inj (h := h₀) _
    ((R.coeff _ H (Finset.ssubset_iff_subset_ne.mp hh).1).symm.trans
      (onT.all_inertia H reserve hh ι hw g hg))

include same ok inside field enough stable in
theorem Realizes.off_index (i : Fin l) (hi : i ∉ H) (hh : insert i H ⊂ D)
    (ne : u i ≠ v i) {w : Dig π n V}
    (mu : T.Marked i (u i) (τ i (u i)) w) (mv : T.Marked i (v i) (τ i (v i)) w)
    (a : Fin M) (ha : a = u i ∨ a = v i) (g : SAV.GK k)
    (hg : g ∈ dec (E i (Y i a)) (F.prime (Y i a))) :
    Z.raw g H ∈ multiples π 1 P := by
  have low := Finset.ssubset_of_subset_of_ssubset (subset_insert i H) hh
  exact onT.adjacent same ∅ H E reserve ok sub inj inside field enough ρ' stable
    i hi (notMem_empty i) ne mu mv (by rwa [empty_union]) (T.coefficient H low)
    (fun g => Z.raw g H) (fun g => R.coeff g _ (Finset.ssubset_iff_subset_ne.mp low).1)
    (fun g => T.raw g (insert i H)) (T.coefficient _ hh) (fun g => Z.raw g (insert i H))
    (fun g => R.coeff g _ (Finset.ssubset_iff_subset_ne.mp hh).1) a ha g hg

end QAInterp.Cut
#print axioms QAInterp.Cut.Realizes.all_inertia
#print axioms QAInterp.Cut.Realizes.off_index
