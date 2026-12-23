import MRField.DigitSilence
import MRField.BudgetLattice

/-! # Loss from omitting the selected prime conditions, one Frobenius value per position -/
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

variable (B : Marks k) (S : Set (Site k)) (θ : Labels k p t)
  (s : Finset Marked) {l : ℕ} (τ : Fin l → Site k)

def frozen (k : Type) [Field k] [NumberField k] (S : Set (Site k)) (s : Finset Marked) :=
  s.filter (fun v => site k v ∈ S)

def evaluate : (GK k → N.Space) →+ (Fin l → N.Space) where
  toFun z i := z (frob B (τ i))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cost_kernel (marks : ∀ v ∈ s, atSite B (site k v) = v)
    (good : ∀ v ∈ s, Ambient.Good A p v.1)
    (moving : ∀ v ∈ s, site k v ∉ S → ∃ i, τ i = site k v) :
    (evaluate N B τ).ker ⊓ space N (full N) θ (frozen k S s) ≤ space N (full N) θ s := by
  rintro z ⟨hz,hw⟩
  refine ⟨hw.1,hw.2.1,?_,fun u hu ha => hw.2.2.2 u hu
    (fun w h => ha w (Finset.mem_filter.mp h).1)⟩
  intro v hv
  by_cases h : site k v ∈ S
  · exact hw.2.2.1 v (Finset.mem_filter.mpr ⟨hv,h⟩)
  obtain ⟨i,hi⟩ := moving _ hv h
  have e : atSite B (τ i) = v := by rw [hi,marks v hv]
  have quiet : ∀ g ∈ quietAt k v, z g = 0 := by
    apply hw.2.2.2 v (good v hv)
    intro w hm he
    exact h (he.symm ▸ (Finset.mem_filter.mp hm).2)
  have vanish : ∀ g ∈ groupAt k v, z g = 0 := by
    have ht : ∀ g ∈ quietAt k (atSite B (τ i)), z g = 0 := by rw [e];exact quiet
    have he : groupAt k v = dec B (τ i) := by rw [← e,in_dec]
    rw [he]
    exact full_dec (zeroGroup hw.1) (hw.1.1.isClosed_fiber 0) (fun g hg => ht g hg)
      (congrFun (show evaluate N B τ z = 0 from hz) i)
  have zero : loc k N.Space v z = 0 := funext fun g => vanish _ g.prop
  change loc k N.Space v z ∈ cut N (full N) θ v
  rw [zero]
  exact AddSubgroup.zero_mem _

theorem cost_image :
    Nat.card ((space N (full N) θ s).map (evaluate N B τ)) ≤ Nat.card (Δ).ker ^ l := by
  let Z := (space N (full N) θ s).map (evaluate N B τ)
  have mem : ∀ z : Z, ∀ i, z.val i ∈ N.parameter.ker := by
    rintro ⟨_,x,hx,rfl⟩ i
    exact hx.2.1 _
  let f : Z → (Fin l → N.parameter.ker) := fun z i => ⟨z.val i,mem z i⟩
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have : Finite N.parameter.ker := first_finite N
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fun,Nat.card_fin] at h
  exact h.trans (Nat.pow_le_pow_left (show Nat.card N.parameter.ker ≤ Nat.card (Δ).ker from
    (N.param_card (delta_surj p t A) (finite_level p t A b)).le) l)

theorem frozen_cost (marks : ∀ v ∈ s, atSite B (site k v) = v)
    (good : ∀ v ∈ s, Ambient.Good A p v.1)
    (moving : ∀ v ∈ s, site k v ∉ S → ∃ i, τ i = site k v) :
    p ^ rnk N (full N) θ (frozen k S s) ≤ p ^ rnk N (full N) θ s * Nat.card (Δ).ker ^ l := by
  have : Finite (space N (full N) θ s) := finite_space N (full N) θ s
  rw [← rank_power,← rank_power]
  let Z : AddSubgroup (GK k → N.Space) := space N (full N) θ (frozen k S s)
  let Q : AddSubgroup (GK k → N.Space) := space N (full N) θ s
  have hf : Finite Q := finite_space N (full N) θ s
  have hle : (evaluate N B τ).ker ⊓ Z ≤ Q := cost_kernel N B S θ s τ marks good moving
  exact (Kernel.card_image Z (evaluate N B τ)).symm.le.trans
    (Nat.mul_le_mul (sub_card hle) (cost_image N B θ (frozen k S s) τ))

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.frozen_cost
