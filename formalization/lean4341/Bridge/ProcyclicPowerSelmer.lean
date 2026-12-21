import Bridge.ProcyclicPowerCycles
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
set_option maxHeartbeats 940000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 230000

namespace ECPoints.Global.RelativeVariety.Model
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.RelativeTwist
open ECPoints.PadicChart
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup KummerPreimage
open Function Filter
open scoped Fin.CommRing Topology Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {a : ℕ}
  {α : Additive North.GQ →+ Fin (p.val ^ (a+1))} (D : Model E p a α)
local notation "N₀" => p.val ^ (a+1)
local notation "B₀" => RelativeTwist.kernel (pow_succ p.val a)
local notation "A₀" => D.variety
local notation "T₀" => RelativeTwist.torsion (B₀) E p
local notation "V₀" => RelativeTwist.Tuples (B₀) (Tate.Geom E)
local notation "H₀" => RelativeTwist.rep (B₀) E p α
local notation "F₀" => H1 (H₀) (𝓝)
local notation "S₀" => RelativeTwist.sel (B₀) E p α
variable (n : ℕ)
local notation "Z₁" => SAV.AbVar.Zn (A₀) ℚ (p.val ^ n)
local notation "H₁" => SAV.AbVar.Hn (A₀) ℚ (p.val ^ n)
local notation "S₁" => SAV.AbVar.Sel (A₀) ℚ (p.val ^ n)

def fromHn : (H₁) →+ (F₀) :=
  QuotientAddGroup.lift ((A₀).Bn ℚ (p.val^n))
    (((boundaries (H₀) (𝓝)).mkQ.toAddMonoidHom).comp (D.fromZn n))
    (by
      rintro z ⟨P,hP,he⟩
      exact (D.fromZn_zero n z).mpr ⟨n,P,hP,he⟩)

theorem fromHn_mk (z : Z₁) :
    D.fromHn n ((A₀).mkHn ℚ _ z) = (boundaries (H₀) (𝓝)).mkQ (D.fromZn n z) := rfl

theorem sel_iff (odd : 3 ≤ p.val) (x : H₁) :
    x ∈ S₁ ↔ D.fromHn n x ∈ S₀ := by
  have po : Odd (p.val ^ n) := (p.property.odd_of_ne_two (by omega)).pow
  have he : (p.val^n : ℕ) • (A₀).toWC ℚ _ x = 0 := by
    rw [← map_nsmul,SAV.AbVar.smul_Hn,map_zero]
  rw [SAV.AbVar.mem_sel_iff,ECPoints.Bridge.sha_finite_places (A₀) Curve.savLift po _ he]
  obtain ⟨z,rfl⟩ := (A₀).mkHn_surjective ℚ _ x
  rw [SAV.AbVar.toWC_mk,D.fromHn_mk,RelativeTwist.mem_sel (B₀) E p α]
  apply forall_congr'
  intro q
  rw [D.local_zero q, ← D.toZ_fromZn n z]
  simp only [D.toZ_apply,D.inclusion_at]


def fromLevel (odd : 3 ≤ p.val) :
    (S₁) →+ (S₀) :=
  ((D.fromHn n).comp (S₁).subtype).codRestrict _ (fun x => (D.sel_iff n odd x.val).mp x.property)

theorem fromLevel_val (odd : 3 ≤ p.val) (x : S₁) :
    (D.fromLevel n odd x).val = D.fromHn n x.val := rfl

theorem fromHn_inc {i j : ℕ} (h : i ≤ j) (x : (A₀).Hn ℚ (p.val ^ i)) :
    D.fromHn j ((A₀).incHn ℚ (pow_dvd_pow p.val h) x) = D.fromHn i x := by
  obtain ⟨z,rfl⟩ := (A₀).mkHn_surjective ℚ _ x
  change D.fromHn j ((A₀).mkHn ℚ _ ((A₀).incZn ℚ (pow_dvd_pow p.val h) z)) = _
  rw [D.fromHn_mk,D.fromHn_mk]
  apply congrArg (boundaries (H₀) (𝓝)).mkQ
  apply D.toZ_injective
  rw [D.toZ_fromZn,D.toZ_fromZn]
  rfl

theorem fromLevel_transition (odd : 3 ≤ p.val) {i j : ℕ} (h : i ≤ j)
    (x : (A₀).Sel ℚ (p.val ^ i)) :
    D.fromLevel j odd ((A₀).transition ℚ p.val i j h x) = D.fromLevel i odd x := by
  exact Subtype.ext (D.fromHn_inc h x.val)

end ECPoints.Global.RelativeVariety.Model

#print axioms ECPoints.Global.RelativeVariety.Model.sel_iff
#print axioms ECPoints.Global.RelativeVariety.Model.fromLevel_transition
