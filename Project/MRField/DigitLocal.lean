import MRField.KernelDigit
import MRField.InertiaNorm

/-! # Local torsion representatives after passing to the changed lattice -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
namespace MRField.ChangeLattice
open Ambient Orbit Isogeny QAInterp MRChecks.Power SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t b : ℕ} [Fact p.Prime] (N : Candidates A p t b)
local notation "ϖ" => Coeff.pi p t
local notation "R" => Coeff.O p t
local notation "M" => Trace A p t
local notation "D" => delta p t (Geom A)
local notation "Y" => Points p t (Geom A)
open OAI.NumberTheory.Transcendence.Arith.Local
local notation "P" => carrier N
variable {φ : GK k →* Indices p t} (hc : IsLocallyConstant φ)
local notation "W" => Change.model A φ hc

theorem ramified_boundary (v : Marked) (hv : suitable A φ v)
    (w : Y) {n : ℕ} (hw : ∀ g ∈ groupAt k v, (p^n) • (W).boundary w g = 0) :
    ∃ y : Y, (p^(n+1)) • y = 0 ∧ ∀ g ∈ groupAt k v, (W).boundary y g = (W).boundary w g := by
  let K := Arch.number k
  let J := localGal K v.2
  let r : J →* GK k := (Arch.group k).symm.toMonoidHom.comp (resK K v.2)
  have cr : Continuous r := (Arch.continuous_back k).comp (continuous_resK K v.2)
  let ρ : DiscreteAction J (Geom A) := {
    act := (pointAction A k).act.comp r
    lc := fun x => ((pointAction A k).lc x).comp_continuous cr }
  let I := (OAI.NumberTheory.Transcendence.Arith.Local.inertia v.1.val).subgroupOf J
  have good : InertiaGood ρ I p := fun i hi =>
    on_inertia v.2 hv.1 (r i) ⟨_,⟨i,hi,rfl⟩,rfl⟩
  have ram : ¬ I ≤ (φ.comp r).ker := by
    intro h
    apply hv.2
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact h hi
  have ht : ∀ g, (p^n) • (twist (LastStep p t) ρ (φ.comp r)
      (hc.comp_continuous cr)).boundary w g = 0 := fun g => hw _ ⟨_,⟨g,rfl⟩,rfl⟩
  obtain ⟨y,hy,he⟩ := inertia_primitive good
    (PowAPI.surj A (AlgebraicClosure k) (show p.Prime from Fact.out).pos) ram w ht
  refine ⟨y,hy,?_⟩
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
  exact congrFun he g

theorem local_cut (θ : Labels k p t) (v : Marked) (hv : suitable A φ v)
    (agree : ∀ g ∈ groupAt k v, θ v g = φ g)
    {z : GK k → P} (w : Y)
    (he : ∀ g ∈ groupAt k v, (z g).val.val (b+1) = (W).boundary w g) :
    loc k N.Space v (digit N ∘ z) ∈ Ambient.cut N (full N) θ v := by
  have ht : ∀ g ∈ groupAt k v, (p^(b+1)) • (W).boundary w g = 0 := by
    intro g hg
    rw [← he g hg]
    apply (ramified p t (pointAction A k) φ hc).killed
    have hstep (n : ℕ) : (D^n) ((z g).val.val n) = 0 := by
      induction n with
      | zero => rw [pow_zero]; exact (z g).val.prop.1
      | succ n ih => rw [pow_succ D,end_mul,← pi_smul,(z g).val.prop.2,ih]
    exact hstep _
  obtain ⟨y,hy,hcob⟩ := ramified_boundary hc v hv w ht
  rw [local_agrees N (full N) θ v hc hv agree]
  apply ((specialize N φ hc).condition_iff (useBlock N (full N) φ hc)
    (on_inertia v.2 hv.1) hv.2 (contained v.2 k) _).mpr
  refine ⟨fun t => digit_killed N (z t.val),b+1+1,N.q y,?_,?_⟩
  · exact (map_nsmul N.q (p^(b+1+1)) y).symm.trans ((congrArg N.q hy).trans N.q.map_zero)
  funext g
  change (specialize N φ hc).action.boundary (N.q y) g.val = N.q ((z g.val).val.val (b+1))
  rw [he g.val g.prop,← hcob g.val g.prop]
  unfold DiscreteAction.boundary
  rw [map_sub]
  rfl

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.local_cut
