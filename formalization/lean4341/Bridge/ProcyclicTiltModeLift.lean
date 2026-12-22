import Bridge.ProcyclicTiltModeStable

/-!
# The width-one event factors through the single-mode field
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes
open Filter Finset
open scoped Topology Classical



open ECPoints.Curve.Record OAI.NumberTheory.RankCircuits XL North Reef
open ECPoints.Conductor ECPoints.Global.NorthBridge
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module IntermediateField NumberField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (d n k : ℕ) (T : Finset Nat.Primes) (u : Nat.Primes → ℕ)
    (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)

local notation "A₀" => level p n
local notation "B₀" => Kummer.linearField E p n
local notation "L₀" => exposure E p (level p n) z ξ
local notation "F₀" => Mode.field p k T u (exposure E p (level p n) z ξ)

variable (lc : IsLocallyConstant ξ) (hk : k ≤ n+1)

variable (e : ℕ) (test : Bool)

variable [Normal ℚ (Mode.field p k T u (exposure E p (level p n) z ξ))]
local notation "r₀" => (AlgEquiv.restrictNormalHom (F₀) (K₁ := QB) (F := ℚ))
local notation "P₀" => event E p d n k T u ξ z e test
local notation "O₀" => liftEvent (r₀) (P₀)

include lc in
theorem same (g h : GQ) (eq : (r₀) g = (r₀) h) :
    (A₀) g = (A₀) h ∧ ξ g = ξ h ∧ residual E p g = residual E p h ∧
      values E p z g = values E p z h ∧ Mode.value p k T u g = Mode.value p k T u h := by
  have he : g⁻¹ * h ∈ (F₀).fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker,MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
    exact eq
  obtain ⟨hl,hu⟩ := (Mode.factors p k T u (L₀) g h).mp he
  rw [exposure,fieldOf,cut_fixing _ (recording_lc _ _ _ _ ((level_lc p n).prodMk lc)),
    MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one,Record.eq_iff] at hl
  exact ⟨congrArg Prod.fst (congrArg Prod.snd hl.1),congrArg Prod.snd (congrArg Prod.snd hl.1),
    congrArg Units.val (congrArg Prod.fst hl.1),hl.2,hu⟩

include lc in
theorem absolute (g : GQ) : (O₀) ((r₀) g) ↔ (P₀) g := by
  apply liftEvent_iff
  intro a b eq
  obtain ⟨ha,hξ,hr,hv,hu⟩ := same E p d n k T u ξ z lc a b eq
  unfold event gate Vanish
  rw [ha,hξ,hr,hv,hu]

include lc in
theorem below : (r₀).ker ≤ (A₀).ker := by
  intro a ha
  have e := same E p d n k T u ξ z lc a 1 ((MonoidHom.mem_ker.mp ha).trans (map_one _).symm)
  exact MonoidHom.mem_ker.mpr (e.1.trans (map_one _))

include lc hk in
theorem above (a : (level p n).ker) (ha : reads E p n ξ k hk T z a = 1) :
    (r₀) a.val = 1 := by
  have he := (sides_one E p n z ξ k hk T a).mp (congrArg Subtype.val ha)
  have hl : a.val ∈ (L₀).fixingSubgroup := by
    rw [exposure,fieldOf,cut_fixing _ (recording_lc _ _ _ _ ((level_lc p n).prodMk lc)),
      MonoidHom.mem_ker]
    exact (record_one E p (A₀) z ξ a).mp he.1
  have hr := ((Kummer.fixing_radicals p n k T a.val).mp he.2).2
  rw [← MonoidHom.mem_ker,IntermediateField.restrictNormalHom_ker]
  refine (fixing_root _ _ a.val).mpr ⟨hl,?_⟩
  rw [Mode.radical,map_prod]
  exact Finset.prod_congr rfl (fun q hq => by rw [map_pow,hr ⟨q,hq⟩])

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.same
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.absolute
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.below
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Modes.above
