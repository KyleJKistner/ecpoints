import MRField.QuietCost
import MRField.DigitSites
import MRField.Release.QAInterpPalette

/-! # A uniform bound at the fixed places, computed using any one retained vertex -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6400
namespace MRField.ChangeLattice
open QAInterp Ambient Orbit Sampling MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Primes Ray Auxiliary Primes.Cells
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M b d n : ℕ}
    [hp : Fact p.Prime] {A : SAV.AbVar k}
    {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b₀ U ε : ℝ} {x i J : ℕ}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b₀ i J ε}
    {r : e.Axes l} (F : r.Panel e.event)
    (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool) (v : F.Vertex)
local notation "ϖ" => Coeff.pi p t
local notation "B₀" => tameMarks k

theorem tame_site (w : Site k) : atSite B₀ w = placeMark w := by
  unfold atSite placeMark
  rw [tameMarks_emb]

theorem at_frozen {φ : SAV.GK k →* Indices p t} {u : Finset Marked}
    (std : standard k u) (hc : Ambient.Covers A φ u) (S : Set (Site k)) :
    Covers B₀ S A φ (frozen k S u) := by
  intro w
  rw [frozen,Finset.mem_filter]
  constructor
  · rintro ⟨hw,hs⟩
    exact ⟨site k w,hs,((tame_site _).trans (std _ hw)).symm,hc.1 _ hw⟩
  rintro ⟨q,hq,rfl,hw⟩
  obtain ⟨z,hz,he⟩ := hc.2 _ hw
  rw [atSite_spec] at he
  refine ⟨?_,by rwa [atSite_spec]⟩
  rwa [tame_site,he,std z hz]

theorem all_moving {u : Finset Marked} {o : orderOf (submark p (m+1) t (F.χ v)) = p^(t+1)}
    (cover : Ambient.Covers A (Character.rotation o) u) :
    ∀ w ∈ u, site k w ∉ QAInterp.fixed F → ∃ i, F.prime (v i) = site k w := by
  intro w hw ho
  by_contra! ne
  exact outside_ram F v _ ho ne (layer_site _ _ o (cover.1 w hw))

theorem frozen_bound {R : ℕ} (hl : limited A p t (m+1) b R (F.χ v)) :
    ∃ (N : Candidates A p t b) (u : Finset Marked),
      Covers B₀ (QAInterp.fixed F) A (comparison F j ht side v) u ∧
      p ^ rnk N (full N) (fun _ => comparison F j ht side v) u ≤ 2^QAInterp.width A p l R := by
  obtain ⟨o,u,hstd,hc,hb,hb'⟩ := hl
  have both : Ambient.Covers A (comparison F j ht side v) u ∧
      budget A p t b R (comparison F j ht side v) u := by
    cases side
    · exact ⟨hc,hb⟩
    exact ⟨reverse_cover u hc,hb'⟩
  obtain ⟨cover,N,hN⟩ := both
  refine ⟨N,_,at_frozen hstd cover _,?_⟩
  have hstep := frozen_cost N B₀ (QAInterp.fixed F) (fun _ => comparison F j ht side v) u
    (fun i => F.prime (v i)) (fun w hw => (tame_site _).trans (hstd w hw))
    (fun w hw => (hc.1 w hw).1) (all_moving F v hc)
  refine hstep.trans ?_
  rw [mul_comm,← level.one,Nat.card_congr (Orbit.residual p t (Geom A)).toEquiv]
  exact width_bound A p l R _ hN

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.frozen_bound
