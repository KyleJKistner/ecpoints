import Bridge.PowerReplacementRationalCyclePair
import Bridge.ProcyclicTiltModeLift
import Bridge.PowerDecisions

/-!
# The concrete abelian cut in a width-one mode test

Use the requested root power, full cyclotomic level and, where
specified, effectiveness for the actual projected prior. These
conditions need no independence between the abelian coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs
open Filter
open scoped Topology Classical
open ECPoints.Curve.Record OAI.NumberTheory.RankCircuits XL North Reef
open ECPoints.Exclusion.PrimeIdeals
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module IntermediateField NumberField
open Modes
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (d n k : ℕ) (T : Finset Nat.Primes) (u : Nat.Primes → ℕ)
    (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)
    (lc : IsLocallyConstant ξ) (hk : k ≤ n+1) (hd : k ≤ d+1)
    (e : ℕ) (test : Bool)

local notation "A₀" => ECPoints.Curve.Record.level p n
local notation "F₀" => Mode.field p k T u (exposure E p (ECPoints.Curve.Record.level p n) z ξ)
local notation "χ₀" => Mode.character p k T u n hk

def side : (A₀).ker →* rootsOfUnity (p.val^k) QB × Sampling.Cyclic p (d+1) where
  toFun a := ((χ₀) (toBase p n a) ^ e, ξ a.val ^ (if test then p.val^k else 0))
  map_one' := by simp
  map_mul' a b := by simp only [map_mul,Subgroup.coe_mul,mul_pow,Prod.mk_mul_mk]

include hd in
theorem side_iff (a : (A₀).ker) :
    a ∈ (side p d n k T u ξ hk e test).ker ↔
    Mode.value p k T u a.val ^ e = 1 ∧ (test = true → Effective p (d+1) k (ξ a.val)) := by
  rw [MonoidHom.mem_ker,Prod.ext_iff]
  change ((χ₀) (toBase p n a)) ^ e = 1 ∧
    (ξ a.val ^ (if test then p.val^k else 0)) = 1 ↔ _
  apply and_congr
  · rw [Subtype.ext_iff,Units.ext_iff,Subgroup.coe_pow,Units.val_pow_eq_pow_val,
      Mode.character_eq,Subgroup.coe_one,Units.val_one]
    rfl
  · cases test
    · simp
    · simp only [↓reduceIte,true_implies]
      exact PowerLocal.power_value p d hd _

local notation "Ψ₀" => side p d n k T u ξ hk e test

variable [Normal ℚ (Mode.field p k T u (exposure E p (ECPoints.Curve.Record.level p n) z ξ))]
local notation "r₀" => (AlgEquiv.restrictNormalHom (F₀) (K₁ := QB) (F := ℚ))
local notation "P₀" => Modes.event E p d n k T u ξ z e test
local notation "O₀" => liftEvent (r₀) (P₀)
local notation "R₀" => MonoidHom.comp (r₀) (MonoidHom.comp
  (Subgroup.subtype (MonoidHom.ker (A₀))) (Subgroup.subtype (MonoidHom.ker (Ψ₀))))

include hd in
theorem restrict_event (y : Gal((F₀)/ℚ)) (h : (O₀) y) :
    ∃ g, (R₀) g = y := by
  obtain ⟨a,rfl,h⟩ := h
  let b : (A₀).ker := ⟨a,h.1.1⟩
  have hb : b ∈ (Ψ₀).ker :=
    (side_iff p d n k T u ξ hk hd e test b).mpr ⟨h.1.2,fun ht => (h.2.2 ht).1⟩
  exact ⟨⟨b,hb⟩,rfl⟩

include lc in
theorem hidden (g : (Ψ₀).ker) (hg : g ∈ (R₀).ker) :
    residual E p g.val.val = 1 ∧ values E p z g.val.val = 0 := by
  have eq : (r₀) g.val.val = (r₀) 1 := (MonoidHom.mem_ker.mp hg).trans (map_one _).symm
  obtain ⟨_,_,hr,hv,_⟩ := same E p d n k T u ξ z lc g.val.val 1 eq
  exact ⟨hr.trans (map_one _),hv.trans (values_one _ _ _)⟩

include hd lc in
theorem event_on_side (g : (Ψ₀).ker) :
    (O₀) ((R₀) g) ↔ width p (residual E p g.val.val) = 1 ∧
      (test = true → Vanish E p z g.val.val) := by
  change (O₀) ((r₀) g.val.val) ↔ _
  rw [absolute E p d n k T u ξ z lc]
  obtain ⟨hm,he⟩ := (side_iff p d n k T u ξ hk hd e test g.val).mp g.property
  have h₁ : (A₀) g.val.val = 1 := g.val.property
  exact ⟨fun h => ⟨h.2.1,fun ht => (h.2.2 ht).2⟩,
    fun h => ⟨⟨h₁,hm⟩,h.1,fun ht => ⟨he ht,h.2 ht⟩⟩⟩

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.side_iff
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.restrict_event
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.hidden
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.event_on_side
