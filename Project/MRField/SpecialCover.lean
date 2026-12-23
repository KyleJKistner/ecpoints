import MRField.ActualSupport
import MRField.MovedGain
import MRField.ResidualInto

/-! # Using one marking of each underlying place on both sides -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l) {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
open OAI.NumberTheory.Transcendence.Arith
open Finset
variable (s : Finset Marked) (χ : Character k)

def represented (χ : Character k) (s : Finset Marked) :=
  ∀ w ∈ Cond.ram (Arch.idele k χ), ∃ v ∈ s, site k v = w

def canonical (χ : Character k) : Finset Marked :=
  (Cond.ram (Arch.idele k χ)).image placeMark

theorem represents : represented χ (canonical χ) :=
  fun w hw => ⟨placeMark w,mem_image_of_mem _ hw,site_mark _⟩

theorem unique_sites : Set.InjOn (site k) (canonical χ : Set Marked) := by
  intro v hv w hw hs
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hw
  rw [site_mark,site_mark] at hs
  rw [hs]

def keep (A : AbVar k) (φ : GK k →* Indices p a) (s : Finset Marked) :=
  s.filter (suitable A φ)

omit hp in
theorem keep_covers {m : ℕ} (h : orderOf (submark p m a χ) = p^(a+1))
    (hs : represented χ s) : Covers A (Character.rotation h) (keep A (Character.rotation h) s) := by
  refine ⟨fun v hv => (mem_filter.mp hv).2,fun v hv => ?_⟩
  obtain ⟨w,hw,he⟩ := hs _ (layer_site χ v h hv)
  exact ⟨w,mem_filter.mpr ⟨hw,transport_suitable he.symm hv⟩,he.symm⟩

omit hp in
theorem reverse_cover (hs : Covers A φ s) : Covers A φ⁻¹ s :=
  ⟨fun v hv => (inv_suitable v).mpr (hs.1 v hv),
   fun v hv => hs.2 v ((inv_suitable v).mp hv)⟩

def gain (H : Block N) (θ : Labels k p a) (v : Marked) : ℤ :=
  Kernel.weight p (Nat.card (cut N H θ v)) - Kernel.weight p (Nat.card H.H)

def within (θ : Labels k p a) (s : Finset Marked) :=
  ∀ H : Block N, ∑ v ∈ s, gain N H θ v ≤ 0

theorem within_of_best (θ : Labels k p a)
    (hs : ∀ v ∈ s, suitable A φ v) (ha : Agrees φ θ s) (hb : balanced (specialize N φ hc) s) :
    within N θ s := by
  intro H
  apply le_trans _ (hb (useBlock N H φ hc))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro v hv
  have h := hs v hv
  exact moved_gain hc N H (groupAt k v) (θ v) (ha v hv)
    (on_inertia v.2 h.1) h.2 (contained v.2 k)

end MRField.Ambient
#print axioms MRField.Ambient.keep_covers
#print axioms MRField.Ambient.within_of_best
