import MRField.Release.QAInterpLower

/-! The proper polynomial in a prescribed lattice. Its source is the
polynomial in the original trace lattice, available without Fits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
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
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool)
  (E : ByOption F) (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (J' : Finset (Fin l))

variable {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    (c₀ : Trace A p t) (T : Transport A p t V P) (h₀ : ℕ)

structure Interpolant where
  source : SAV.GK k → Finset (Fin l) → Trace A p t
  raw : SAV.GK k → Finset (Fin l) → P
  top : ∀ g, source g (insert j J') = 0
  missing : ∀ g, raw g (insert j J') = 0
  read : ∀ g, ∀ H ⊂ insert j J', eval (Coeff.pi p t) (source g) H =
      panelShift F j ht side Y u v c₀ H g
  scale : ∀ g, ∀ H ⊆ insert j J',
      T.f (source g H) = Coeff.pi p t ^ h₀ • T.inc (raw g H)
  outside : ∀ g H, ¬ H ⊆ insert j J' → raw g H = 0

variable {F j ht ref side E Y u v J' c₀ T h₀}
local notation "box" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "X" => panelShift F j ht side Y u v c₀
local notation "π" => Coeff.pi p t

theorem LowerFaces.lift (L : LowerFaces F j ht ref E Y u v J' n d)
    (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ComparisonBound F j ht d) (ok : NormalOptions F ht E)
    (fits : Scaled.Fits π h₀ T.f T.inc X box) :
    Nonempty (Interpolant F j ht side Y u v J' c₀ T h₀) := by
  obtain ⟨raw,top,read⟩ := L.source side odd reserve bound ok c₀
  obtain ⟨z,missing,eq,_,hout⟩ :=
    Scaled.lift_raw π h₀ T.f T.inc X box T.reg raw read top fits
  exact ⟨⟨raw,z,top,missing,read,eq,hout⟩⟩

theorem LowerFaces.unscaled (L : LowerFaces F j ht ref E Y u v J' n d)
    (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ComparisonBound F j ht d) (ok : NormalOptions F ht E)
    (b : Bool) (shift : Trace A p t) :
    Nonempty (Interpolant F j ht b Y u v J' shift (original A p t) 0) := by
  obtain ⟨raw,top,read⟩ := L.source b odd reserve bound ok shift
  obtain ⟨z,missing,eq,_,hout⟩ :=
    Scaled.lift_raw π 0 LinearMap.id LinearMap.id _ _ (regular_tate _ _ _) raw read top
      (Scaled.identity π (regular_tate _ _ _) _ _ raw read)
  exact ⟨⟨raw,z,top,missing,read,eq,hout⟩⟩

namespace Interpolant
variable (I : Interpolant F j ht side Y u v J' c₀ T h₀)

theorem coefficient (H : Finset (Fin l)) (hh : H ⊂ box) :
    diff X ∅ H = π^#H • (fun g => I.source g H) :=
  recover_raw π X box I.source I.read H hh

theorem evaluation (g : SAV.GK k) (H : Finset (Fin l)) (hh : H ⊂ box) :
    T.f (X H g) = π^h₀ • T.inc (eval π (I.raw g) H) := by
  rw [← I.read g H hh]
  exact Scaled.evaluation T.f T.inc box I.source I.raw I.scale g H
    (Finset.ssubset_iff_subset_ne.mp hh).1

theorem total (g : SAV.GK k) :
    T.f (eval π (I.source g) box) = π^h₀ • T.inc (eval π (I.raw g) box) :=
  Scaled.evaluation T.f T.inc box I.source I.raw I.scale g box (Finset.Subset.refl _)

variable (L : LowerFaces F j ht ref E Y u v J' n d)
include L

theorem proper (g r : SAV.GK k) (H : Finset (Fin l)) (hh : H ⊂ box) :
    MRChecks.Action.factor π (slope G₀ u v (actSign p t side) g) H (j::J'.toList) •
      T.twist (weight G₀ u v (actSign p t side) ∅) g (eval π (I.raw r) H) -
      eval π (I.raw (g*r)) H + eval π (I.raw g) H = 0 := by
  let a := weight G₀ u v (actSign p t side) ∅
  refine Scaled.equation T.f T.inc T.reg T.inj box I.source I.raw I.scale
    (base G₀ u v (actSign p t side) (actionOn A p t) ∅)
    (fun g => a g • T.ambient g) (T.twist a) ?_ ?_ g r H
    (Finset.ssubset_iff_subset_ne.mp hh).1 _ ?_
  · intro g x
    exact (map_smul T.f (a g) (actionOn A p t g x)).trans (congrArg (a g • ·) (T.project g x))
  · intro g x
    exact (map_smul T.inc (a g) (T.act g x)).trans (congrArg (a g • ·) (T.stable g x))
  exact raw_exact F j ht side Y u v c₀ J' I.source I.read L.hit L.out g r H hh

theorem continuous {b₀ : ℕ} (inside : ∀ z : V, π^b₀ • z ∈ LinearMap.range T.inc)
    (H : Finset (Fin l)) (q : ℕ) :
    IsLocallyConstant (fun g => (Submodule.Quotient.mk (I.raw g H) : Dig π q P)) := by
  by_cases hh : H ⊆ box
  · exact Scaled.continuous T.f T.inc T.reg T.inj box I.source I.raw I.scale inside H hh
      (raw_continuous F j ht side Y u v c₀ J' I.source I.read L.hit L.same I.top H hh) q
  simp only [I.outside _ _ hh]
  exact IsLocallyConstant.const _

theorem unramified (reserve : bad A p ⊆ s.S)
    (H : Finset (Fin l)) {q : Nat.Primes} (ι : qbar →+* Local.Qpbar q.val)
    (hw : finPlace (Arch.number k) ι ∉ faceSites F Y u v ∅ H)
    (g : GK (Arch.number k)) (hg : g ∈ inertiaAt (Arch.number k) ι) :
    I.raw ((Arch.group k).symm g) H = 0 := by
  by_cases hh : H ⊆ box
  · by_cases he : H = box
    · subst H
      exact I.missing _
    exact scaled_all_inertia F j ht side Y u v c₀ J' I.source I.read L.hit reserve
      T.f T.inc T.reg T.inj h₀ I.raw I.scale H (Finset.ssubset_iff_subset_ne.mpr ⟨hh,he⟩)
      ι hw g hg
  exact I.outside _ _ hh

end Interpolant
end QAInterp
#print axioms QAInterp.LowerFaces.lift
#print axioms QAInterp.LowerFaces.unscaled
#print axioms QAInterp.Interpolant.coefficient
#print axioms QAInterp.Interpolant.evaluation
#print axioms QAInterp.Interpolant.total
#print axioms QAInterp.Interpolant.proper
#print axioms QAInterp.Interpolant.continuous
#print axioms QAInterp.Interpolant.unramified
