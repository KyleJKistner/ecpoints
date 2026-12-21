import Bridge.ProcyclicSamplingEvent
import Bridge.RadicalFields

/-!
# Cyclotomic specialization with every radical coordinate fixed

At level n+1, all Kummer coordinates of level k ≤ n+1 are fixed
simultaneously. The linear action and the coordinates may be entangled.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p


open Record.Kummer

variable (n : ℕ)
def toBase : (level p n).ker ≃* BaseGal p n :=
  MulEquiv.subgroupCongr (cut_fixing (level p n) (level_lc p n)).symm

theorem special_iff (g h : BaseGal p n) :
    special E p n g = special E p n h ↔ (L) g.val = (L) h.val :=
  ⟨fun e => congrArg Matrix.toLin' (congrArg Subtype.val e),
    fun e => Subtype.ext (Matrix.toLin'.injective e)⟩

variable [Fintype ι] (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (z : ι → Cycle E p) (hz : LinearIndependent (ZMod p) (classes E p z))
    (ξ : BaseGal p n →* B)

include hp hi hz in
theorem simultaneous (g : BaseGal p n) (y : ι → V) :
    ∃ h : BaseGal p n, special E p n h = special E p n g ∧ ξ h = ξ g ∧
      (∀ (k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes),
        labels p n k hk T h = labels p n k hk T g) ∧ values E p z h.val = y := by
  obtain ⟨s,_,hs⟩ := commutator_values E p (level p n) hp hi (classes E p z) hz
  obtain ⟨u,_,hu,hy⟩ := hs (y - values E p z g.val)
  let w := Scalar.comm (toBase p n s) (toBase p n u)
  have hw : (L) w.val = 1 := hu
  have hv : values E p z w.val = y - values E p z g.val := funext hy
  have hc := Scalar.comm_mem (toBase p n s) (toBase p n u)
  refine ⟨w*g,(special_iff E p n _ _).mpr ?_,?_,?_,?_⟩
  · rw [Subgroup.coe_mul,map_mul,hw,one_mul]
  · rw [map_mul,show ξ w = 1 from Scalar.fixes_abelian hc ξ,one_mul]
  · intro k hk T
    rw [map_mul,show labels p n k hk T w = 1 from Scalar.fixes_abelian hc _,one_mul]
  · funext i
    rw [Subgroup.coe_mul,values_mul,hw,Module.End.one_apply,hv,Pi.sub_apply,sub_add_cancel]

variable (k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
abbrev withLabels := (ξ.prod (labels p n k hk T)).comp (toBase p n).toMonoidHom

theorem withLabels_apply (g : (level p n).ker) (i : T) :
    (((withLabels p n ξ k hk T g).2 i).val : QB) =
      g.val (Mode.root p k i.val) / Mode.root p k i.val := rfl


include hp hi hz in
theorem radical_count [Finite B]
    (P : Module.End (ZMod p) (V) → B → Labels T (p.val ^ k) → Prop)
    (d : ℕ) (hw : ∀ g : BaseGal p n, P ((L) g.val) (ξ g) (labels p n k hk T g) →
      width p ((L) g.val) = d) :
    let α := withLabels p n ξ k hk T
    let A₀ := event E p (level p n) z α (fun r b => P r b.1 b.2)
    Nat.card {g // A₀ g} = p.val ^ (d * Fintype.card ι) *
      Nat.card {g // A₀ g ∧ zeroTest E p (level p n) z α g} := by
  exact event_count E p (level p n) z (withLabels p n ξ k hk T)
    (fun r b => P r b.1 b.2) hp hi hz d (fun g => hw (toBase p n g))

include hp hi in
theorem level_degree [Finite B] (ψ : (level p n).ker →* B) :
    Nat.card (Recorded E p (level p n) z ψ) ≤
      Nat.card (Delta E p) * Nat.card B * p.val ^ (2 * Fintype.card ι) := by
  rw [← restricted_odd E p n hp hi]
  refine (recorded_le E p (level p n) z ψ).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

include hp hi in
theorem exposure_degree (a : ℕ) (η : (level p n).ker →* Multiplicative (ZMod (p.val ^ a)))
    (h₂ : Fintype.card ι = 2) :
    Nat.card (Recorded E p (level p n) z η) ≤ Nat.card (Delta E p) * p.val ^ (a+4) := by
  have he : Nat.card (Multiplicative (ZMod (p.val ^ a))) = p.val ^ a :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  simpa only [he,h₂,mul_assoc,pow_add] using level_degree E p n hp hi z η

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.special_iff
#print axioms ECPoints.Curve.Sampling.simultaneous
#print axioms ECPoints.Curve.Sampling.radical_count
#print axioms ECPoints.Curve.Sampling.level_degree
#print axioms ECPoints.Curve.Sampling.exposure_degree
