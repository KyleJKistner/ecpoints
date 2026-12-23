import MRField.WideChoices
import MRField.SlotSample

/-! # Ramification outside a history for the quotient of actual old sites -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6800
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}

namespace Experiment
open Symbols Finset
open scoped BigOperators
open Ambient Orbit
variable {s' : Setup h (p^(m+1))}
    (e : Experiment s' Auxiliary.byOrder E x U a b i J ε) (hj : Sum.inr (j,none) ∈ e.T)
    {d l : ℕ} (hd : d < m+1) (V : SAV.AbVar k)
local notation "slots" => e.Retained (e.entry hj)
local notation "pairs" => e.Decorated (e.entry hj)
local notation "q₀" => p^(m+1)
open Uniform Function
variable (μ : Places k (p^(m+1))) (hn : 1 < p^(m+1)) (t : Bool × Candidates V p d l)
variable (δ : ℝ)
local notation "mark₀" => e.entry hj
local notation "flags" => e.staticSlot mark₀
local notation "C" => e.boundedCode hj V hd μ hn t
local notation "π₁" => reportCell C δ flags
variable (y : Uniform.Record (reportCell (e.boundedCode hj V hd μ hn t) δ (e.staticSlot (e.entry hj))))
local notation "fibres" => Uniform.Cell π₁ y
local notation "draw" => Uniform.forget π₁ y
variable (clean : ∀ v ∉ s'.S, Good V p v.resPrime)
    (z₀ : ∀ u, Uniform.Cell (reportCell (e.boundedCode hj V hd μ hn t) δ
      (e.staticSlot (e.entry hj))) y u)
local notation "R" => e.wide hj hd V μ hn t δ y clean z₀
open MRChecks.Quotas

open Change Local Place Frobenius
local notation "K₀" => Arch.number k
local notation "back" => MulEquiv.toMonoidHom (MulEquiv.symm (Arch.group k))

theorem past_places (r : Finset slots) (u : slots) (hu : u ∉ r) (hl : (R).live u)
    (z : ∀ u, fibres u) (v : Marked) (hv : v ∈ (R).sites r z) :
    (Ambient.site k v).resPrime ∈ e.blocked (e.withLabels hj hn (draw z)) u.val := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  have hw' : w.val ≠ u.val := by
    intro he
    obtain rfl : w = u := Subtype.ext he
    rcases mem_union.mp hw with h|h
    · exact (R).disjoint w h hl
    exact hu (mem_filter.mp h).1
  apply mem_union_right
  refine mem_image.mpr ⟨⟨w.val,hw'⟩,mem_univ _,?_⟩
  change (e.site (e.withLabels hj hn (draw z)) w.val).resPrime =
    (Ambient.site k (μ.point (draw z w).1.val)).resPrime
  rw [μ.atPoint,site,e.with_at]

variable {Γ D : Type} [Group Γ] [Group D]
    {π : SAV.GK k →* Γ} {φ : SAV.GK k →* D}

theorem silent_history (r : Finset slots) (u : slots) (hu : u ∉ r) (hl : (R).live u)
    (z : ∀ u, fibres u) (he : (φ.comp back).ker = GKrel K₀ L)
    (hq : ∀ v : Marked, Good V p v.1 →
      (∀ t ∈ (R).sites r z, Ambient.site k v ≠ Ambient.site k t) →
      ∀ g ∈ quietAt k v, g ∈ φ.ker → π g = 1) :
    Quiet (π.comp back) (e.blocked (e.withLabels hj hn (draw z)) u.val) := by
  intro q ha ι g hg
  let v : Marked := ⟨q,ι⟩
  have hr : (Ambient.site k v).resPrime = q := Subtype.ext (resPrime_finPlace K₀ ι)
  have outside : Ambient.site k v ∉ s'.S := fun h =>
    ha (by rw [← hr]; exact mem_union_left _ (mem_union_right _ (mem_image_of_mem FinPlace.resPrime h)))
  have hv : Good V p q := hr ▸ clean _ outside
  have hc : Clear L q := hr ▸ s'.safe _ outside
  refine hq v hv ?_ _ ⟨_,⟨g,hg,rfl⟩,rfl⟩ ?_
  · intro v' ht ht'
    apply ha
    rw [← hr,ht']
    exact e.past_places hj hd V μ hn t δ y clean z₀ r u hu hl z v' ht
  change resK K₀ ι g ∈ (φ.comp back).ker
  rw [he]
  exact (mem_localGal L ι).mp (hc ι hg)

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.past_places
#print axioms MRField.Sampling.Experiment.silent_history
