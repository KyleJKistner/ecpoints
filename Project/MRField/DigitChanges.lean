import MRField.DigitTests
import MRField.Release.QAInterpIndependence

/-! # Test independence of the moving choices after a change of lattice -/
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
local notation "Δ" => delta p t (Geom A)
local notation "Y" => Points p t (Geom A)
open OAI.NumberTheory.Transcendence.Arith.Local
local notation "P" => carrier N
variable {φ : GK k →* Indices p t} (hc : IsLocallyConstant φ)
local notation "W" => Change.model A φ hc

variable {V : Type} (places : V → Set (GK k)) (ψ : V → GK k → Indices p t)
    (I : Set (GK k))

theorem change_marks {S : Set (Site k)} (B B' : Marks k) (read : ∀ w ∉ S, ReadsP p B w)
    (safe : ∀ w ∉ S, Ambient.Good A p w.resPrime) :
    reductions N places ψ (B.τ '' Sᶜ) ≤ reductions N places ψ (B'.τ '' Sᶜ) := by
  intro z hz
  obtain ⟨y,hy,_,cross,off⟩ := testing N places ψ (B.τ '' Sᶜ) ⟨z,hz⟩
  obtain ⟨x,⟨⟨loc,_⟩,eq⟩,rfl⟩ := Submodule.mem_map.mp hz
  refine Submodule.mem_map.mpr ⟨x,⟨⟨loc,?_⟩,eq⟩,rfl⟩
  refine (Submodule.mem_iInf _).mpr fun g => (Submodule.mem_iInf _).mpr fun hg => ?_
  change x g ∈ multiples ϖ 1 P
  apply (digit_zero N _).mp
  rw [← (digit_eq N (y g) (x g)).mpr (congrFun hy g)]
  obtain ⟨w,hw,rfl⟩ := hg
  let a := atSite B w
  let a' := atSite B' w
  have good := safe w hw
  have hk (t : GK k) : (digit N ∘ y) t ∈ N.parameter.ker := digit_killed N _
  have hi : ∀ g ∈ quietAt k a, (digit N ∘ y) g = 0 := by
    apply read w hw (zeroGroup cross) (open_zeroGroup cross) _ (off _ ⟨w,hw,rfl⟩)
    intro g hg
    exact (crossed_pow cross (fun t => neutral_unramified N a good _ hg _ (hk t)) p).trans
      ((neutral N).killed_first (hk g))
  exact mark_zero (neutral_unramified N) cross hk (v := a') (w := a) good
    ((atSite_spec B' w).trans (atSite_spec B w).symm) hi _ (mark_mem B' w)

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.change_marks
