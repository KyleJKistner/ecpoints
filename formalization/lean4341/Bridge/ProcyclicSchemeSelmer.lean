import Bridge.ProcyclicSchemeCycles
import Bridge.RationalPlaces
import OAI.NumberTheory.ShaAV.Selmer.Finite

/-!
# Exact comparison of Selmer membership at each level

At odd p the archimedean condition is automatic. For each finite prime
the local principal condition is transported through the explicit geometric
point equivalence. This statement imposes no condition on rational torsion.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 220000

namespace ECPoints.Global.CyclotomicVariety.Model
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Global.NorthBridge.Signed
open ECPoints.PadicChart
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup
open Selmer.SwitchRing.Frame.Arithmetic KummerPreimage
open Function Filter
open scoped Fin.CommRing Topology Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {α : Additive North.GQ →+ Fin p.val} (D : Model E p α)
local notation "A₀" => D.variety
local notation "T₀" => absolutePrimary E p
local notation "V₀" => absoluteTuples E p
variable {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α

local notation "F₀" => H1 (H₀) (𝓝)
local notation "S₀" => absoluteSelWith E p C α
variable (n : ℕ)
local notation "Z₁" => SAV.AbVar.Zn (A₀) ℚ (p.val ^ n)
local notation "H₁" => SAV.AbVar.Hn (A₀) ℚ (p.val ^ n)
local notation "S₁" => SAV.AbVar.Sel (A₀) ℚ (p.val ^ n)

def fromHn : letI := M₀; (H₁) →+ (F₀) :=
  letI := M₀
  QuotientAddGroup.lift ((A₀).Bn ℚ (p.val^n))
    (((boundaries (H₀) (𝓝)).mkQ.toAddMonoidHom).comp (D.fromZn C n))
    (by
      rintro z ⟨P,hP,he⟩
      exact (D.fromZn_zero C n z).mpr ⟨n,P,hP,he⟩)

theorem fromHn_mk (z : Z₁) :
    letI := M₀
    D.fromHn C n ((A₀).mkHn ℚ _ z) = (boundaries (H₀) (𝓝)).mkQ (D.fromZn C n z) := rfl

theorem sel_iff (odd : 3 ≤ p.val) (x : H₁) :
    letI := M₀
    x ∈ S₁ ↔ D.fromHn C n x ∈ S₀ := by
  let := M₀
  have po : Odd (p.val ^ n) := (p.property.odd_of_ne_two (by omega)).pow
  have he : (p.val^n : ℕ) • (A₀).toWC ℚ _ x = 0 := by
    rw [← map_nsmul,SAV.AbVar.smul_Hn,map_zero]
  rw [SAV.AbVar.mem_sel_iff,ECPoints.Bridge.sha_finite_places (A₀) Curve.savLift po _ he]
  obtain ⟨z,rfl⟩ := (A₀).mkHn_surjective ℚ _ x
  rw [SAV.AbVar.toWC_mk,D.fromHn_mk,absolute_mem E p C α]
  apply forall_congr'
  intro q
  rw [D.local_zero q, ← D.toZ_fromZn C n z]
  simp only [D.toZ_apply,D.inclusion_at]


def fromLevel (odd : 3 ≤ p.val) :
    letI := M₀
    (S₁) →+ (S₀) :=
  letI := M₀
  ((D.fromHn C n).comp (S₁).subtype).codRestrict _ (fun x => (D.sel_iff C n odd x.val).mp x.property)

theorem fromLevel_val (odd : 3 ≤ p.val) (x : S₁) :
    letI := M₀
    (D.fromLevel C n odd x).val = D.fromHn C n x.val := rfl

theorem fromHn_inc {i j : ℕ} (h : i ≤ j) (x : (A₀).Hn ℚ (p.val ^ i)) :
    letI := M₀
    D.fromHn C j ((A₀).incHn ℚ (pow_dvd_pow p.val h) x) = D.fromHn C i x := by
  let := M₀
  obtain ⟨z,rfl⟩ := (A₀).mkHn_surjective ℚ _ x
  change D.fromHn C j ((A₀).mkHn ℚ _ ((A₀).incZn ℚ (pow_dvd_pow p.val h) z)) = _
  rw [D.fromHn_mk,D.fromHn_mk]
  apply congrArg (boundaries (H₀) (𝓝)).mkQ
  apply D.toZ_injective C
  rw [D.toZ_fromZn,D.toZ_fromZn]
  rfl

theorem fromLevel_transition (odd : 3 ≤ p.val) {i j : ℕ} (h : i ≤ j)
    (x : (A₀).Sel ℚ (p.val ^ i)) :
    letI := M₀
    D.fromLevel C j odd ((A₀).transition ℚ p.val i j h x) = D.fromLevel C i odd x := by
  let := M₀
  exact Subtype.ext (D.fromHn_inc C h x.val)

end ECPoints.Global.CyclotomicVariety.Model

#print axioms ECPoints.Global.CyclotomicVariety.Model.sel_iff
#print axioms ECPoints.Global.CyclotomicVariety.Model.fromLevel_transition
