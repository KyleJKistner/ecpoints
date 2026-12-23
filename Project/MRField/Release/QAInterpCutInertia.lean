import MRField.Release.QAInterpCutSites

/-! Unramified coefficients at all prolongations away from a proper face. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
namespace QAInterp.Cut.OnTrace
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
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
  (B H : Finset (Fin l)) {y : SAV.GK k → V}
local notation "π" => Coeff.pi p t
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => shifted G₀ u v (actSign p t side) ρ z shift
local notation "Z" => fun S => F.corner Y (QAInterp.vertex u v S)
variable (reserve : bad A p ⊆ s.S)
include onT reserve

theorem out_zero (marks : Marks k) (S : Finset (Fin l)) (hs : S ⊂ D)
    (w : Site k) (hw : w ∉ fixed F) (off : ∀ i, F.prime ((Z S) i) ≠ w)
    (g : SAV.GK k) (hg : g ∈ Ambient.inertiaRegion (marks.emb w) k) :
    X S g = 0 := by
  have one : atVertex G₀ u v side S g = 1 := signed_one side ((G₀).order _) _
    (unramified_group marks _ w (outside_ram F _ w hw off) g hg)
  have hc : BoundaryAt A (atVertex G₀ u v side S) marks w (fun g => inc (X S g)) := by
    intro q
    exact (onT.vertex (fun _ : Unit => dec marks w) (fun _ => atVertex G₀ u v side S) S hs
      (fun _ _ _ => rfl) q).2 ()
  obtain ⟨g,hg,rfl⟩ := hg
  have hi : Arch.group k ((Arch.group k).symm g) ∈ inertiaAt (Arch.number k) (marks.emb w) :=
    by rwa [MulEquiv.apply_symm_apply]
  have safe := safe_out A (w := w) (fun h => hw (.inl (reserve h))) (marks.emb w)
    ((Arch.group k).symm g) hi
  apply onT.inj
  rw [map_zero]
  exact hc.trivial (inertiaAt_le_decompAt _ _ hi) safe one

theorem unramified (marks : Marks k) (hh : B ∪ H ⊂ D) (hy : diff X B H = π^#H • y)
    (w : Site k) (hw : w ∉ faceSites F Y u v B H)
    (g : SAV.GK k) (hg : g ∈ Ambient.inertiaRegion (marks.emb w) k) : y g = 0 := by
  apply T.reg (#H)
  dsimp only
  rw [smul_zero]
  have eq : π^#H • y g = diff X B H g := congrFun hy.symm g
  rw [eq,diff,Finset.sum_apply]
  refine sum_eq_zero fun S hS => ?_
  have sub := mem_powerset.mp hS
  have he := onT.out_zero reserve marks (B ∪ S) (Finset.ssubset_of_subset_of_ssubset
    (union_subset subset_union_left (sub.trans subset_union_right)) hh) w
    (fun h => hw (.inl h)) (fun i h => hw (.inr ⟨S,sub,i,h⟩)) g hg
  rw [Pi.smul_apply,he,smul_zero]

theorem all_inertia (hh : H ⊂ D) {q : Nat.Primes} (ι : qbar →+* Qpbar q.val)
    (hw : finPlace (Arch.number k) ι ∉ faceSites F Y u v ∅ H)
    (g : GK (Arch.number k)) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    T.raw ((Arch.group k).symm g) H = 0 := by
  let w := finPlace (Arch.number k) ι
  have hs : w ∉ s.S := fun h => hw (.inl (.inl h))
  exact inertia_all w ((s.safe _ hs).below h) (fun g => T.raw g H = 0)
    (fun marks => onT.unramified ∅ H reserve marks (by rwa [empty_union])
      (T.coefficient H hh) w hw) ι rfl g hg

end QAInterp.Cut.OnTrace
#print axioms QAInterp.Cut.OnTrace.out_zero
#print axioms QAInterp.Cut.OnTrace.unramified
#print axioms QAInterp.Cut.OnTrace.all_inertia
