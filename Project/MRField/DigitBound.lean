import MRField.DigitTests
import MRField.DigitSites
import MRField.ResidualStart

/-! # Map the common residual group into the locally constrained space from the sampling estimate -/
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

variable (B : Marks k) (S : Set (Site k)) (ψ : (↥S) → GK k → Indices p t)
    (θ : Labels k p t) (s : Finset Marked)
abbrev regionAt (B : Marks k) (S : Set (Site k)) (w : ↥S) := dec B w.val
local notation "U" => regionAt B S
local notation "I₀" => B.τ '' Sᶜ

variable (agree : ∀ w : ↥S, ∀ g ∈ dec B w.val, φ g = ψ w g)
    (aligned : ∀ v ∈ s, ∀ g ∈ groupAt k v, θ v g = φ g)
    (cover : Covers B S A φ s)
    (tame : ∀ w ∉ S, DetectsInertia B w)
include hc agree aligned cover tame

theorem into_space {y : GK k → P} (ly : forget N y ∈ conditions A (U) ψ)
    (cross : (neutral N).action.crossed (digit N ∘ y)) (off : ∀ g ∈ I₀, digit N (y g) = 0) :
    digit N ∘ y ∈ space N (full N) θ s := by
  have localAt (w : Site k) (hw : w ∈ S) :
      ∃ u : Y, ∀ g ∈ groupAt k (atSite B w), (y g).val.val (b+1) = (W).boundary u g := by
    rw [in_dec]
    exact test_boundary N hc (U) ψ ly ⟨w,hw⟩ (agree ⟨w,hw⟩)
  have hk (g : GK k) : N.parameter ((digit N ∘ y) g) = 0 := digit_killed N _
  refine ⟨cross,hk,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl,hs⟩ := (cover v).mp hv
    obtain ⟨u,hu⟩ := localAt w hw
    exact local_cut N hc θ _ hs (aligned _ hv) u hu
  intro v hv ha
  let w := site k v
  have he : site k v = site k (atSite B w) := (atSite_spec B w).symm
  have good : Ambient.Good A p w.resPrime := by
    unfold w
    rwa [site_prime]
  apply mark_zero (neutral_unramified N) cross hk hv he
  by_cases hw : w ∈ S
  · have quiet : quietAt k (atSite B w) ≤ φ.ker := by
      by_contra ne
      exact ha _ ((cover _).mpr ⟨w,hw,rfl,good,ne⟩) he
    obtain ⟨u,hu⟩ := localAt w hw
    exact quiet_boundary N hc _ good quiet u hu
  exact silent N cross hk (tame _ hw) good (off _ ⟨w,hw,rfl⟩)

theorem residual_embedding :
    Nonempty (reductions N (U) ψ I₀ ↪ space N (full N) θ s) := by
  choose y h using testing N (U) ψ I₀
  refine ⟨⟨fun x => ⟨digit N ∘ y x,into_space N hc B S ψ θ s agree aligned cover tame
    (h x).2.1 (h x).2.2.1 (h x).2.2.2⟩,?_⟩⟩
  intro a c e
  apply Subtype.ext
  rw [← (h a).1,← (h c).1]
  exact funext fun g => (digit_eq N _ _).mp (congrFun (congrArg Subtype.val e) g)

theorem digit_list {d : ℕ} (bound : p ^ rnk N (full N) θ s ≤ 2^d) :
    ∃ list : Fin d → GK k, Detects (T := ↥(carrier N)) ϖ (representation N)
      (tests N (U) ψ) I₀ list := by
  have : Finite (space N (full N) θ s) := finite_space N (full N) θ s
  obtain ⟨list,detect⟩ := QAInterp.select d (space N (full N) θ s)
    ((rank_power N (full N) θ s).le.trans bound)
  refine ⟨list,?_⟩
  intro x hx he
  obtain ⟨y,hy,local_y,cross,off⟩ := testing N (U) ψ I₀ ⟨x,hx⟩
  have hy' : QAInterp.reduce (T := ↥(carrier N)) ϖ y = x := hy
  have hs := into_space N hc B S ψ θ s agree aligned cover tame local_y cross off
  have hz : digit N ∘ y = 0 := by
    apply detect _ hs
    intro i
    exact ((digit_eq N (y (list i)) 0).mpr
      ((congrFun hy' (list i)).trans (he i))).trans (digit N).map_zero
  rw [← hy']
  funext g
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((digit_zero N (y g)).mp (congrFun hz g))

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.residual_embedding
#print axioms MRField.ChangeLattice.digit_list
