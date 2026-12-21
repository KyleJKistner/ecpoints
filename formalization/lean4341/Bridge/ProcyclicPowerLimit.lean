import Bridge.ProcyclicPowerSelmer
import OAI.NumberTheory.ShaAV.Selmer.Infinite

/-!
# The full all-places Selmer group of the cyclotomic variety

The proof uses compactness to bound each primary cocycle at a common
finite level. A primitive need not be killed by that same power, so for
injectivity we pass to a larger level. The proof does not require finiteness
of the Tate-Shafarevich group or vanishing of rational torsion.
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

variable (odd : 3 ≤ p.val)
local notation "S∞" => SAV.AbVar.SelInf (A₀) ℚ p.val

def fromLimit (odd : 3 ≤ p.val) :
    (S∞) →+ (S₀) :=
  AddCommGroup.DirectLimit.lift _ ((A₀).transition ℚ p.val) _
    (fun i => D.fromLevel i odd) (fun _ _ h => D.fromLevel_transition odd h)

theorem fromLimit_ofLevel (x : S₁) :
    D.fromLimit odd ((A₀).ofLevel ℚ p.val n x) = D.fromLevel n odd x := by
  exact AddCommGroup.DirectLimit.lift_of (f := (A₀).transition ℚ p.val) _
    (fun i => D.fromLevel i odd) (fun _ _ h => D.fromLevel_transition odd h) n x

theorem vanishes_later (x : S₁) :
    D.fromHn n x.val = 0 → ∃ j hij, (A₀).transition ℚ p.val n j hij x = 0 := by
  intro hv
  obtain ⟨z,hz⟩ := (A₀).mkHn_surjective ℚ _ x.val
  rw [←hz,D.fromHn_mk,D.fromZn_zero] at hv
  obtain ⟨r,P,hP,hz'⟩ := hv
  let j := max n r
  have hj : n ≤ j := le_max_left ..
  refine ⟨j,hj,Subtype.ext ?_⟩
  change (A₀).incHn ℚ (pow_dvd_pow p.val hj) x.val = 0
  rw [← hz]
  change (A₀).mkHn ℚ _ ((A₀).incZn ℚ (pow_dvd_pow p.val hj) z) = 0
  exact (SAV.AbVar.mkHn_eq_zero _ _ _ _).mpr
    ⟨P,SAV.AbVar.killed (pow_dvd_pow p.val (le_max_right n r)) hP,hz'⟩

theorem fromLimit_injective :
    Injective (D.fromLimit odd) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨i,y,rfl⟩ := (A₀).exists_ofLevel ℚ p.val x
  rw [D.fromLimit_ofLevel]
  intro hy
  have hv : D.fromHn i y.val = 0 := congrArg Subtype.val hy
  obtain ⟨j,hij,h⟩ := D.vanishes_later i y hv
  rw [← (A₀).ofLevel_transition ℚ p.val hij,h,map_zero]


theorem fromLimit_surjective :
    Surjective (D.fromLimit odd) := by
  intro y
  obtain ⟨z,hz⟩ := (boundaries (H₀) (𝓝)).mkQ_surjective y.val
  obtain ⟨i,x,rfl⟩ := D.some_level z
  have hx : D.fromHn i ((A₀).mkHn ℚ _ x) = y.val :=
    (D.fromHn_mk i x).trans hz
  have hm : (A₀).mkHn ℚ _ x ∈ (A₀).Sel ℚ (p.val ^ i) := by
    rw [D.sel_iff i odd,hx]
    exact y.property
  refine ⟨(A₀).ofLevel ℚ p.val i ⟨_,hm⟩,?_⟩
  rw [D.fromLimit_ofLevel]
  exact Subtype.ext hx

def selmerEquiv (odd : 3 ≤ p.val) :
    (S∞) ≃+ (S₀) :=
  AddEquiv.ofBijective (D.fromLimit odd)
    ⟨D.fromLimit_injective odd,D.fromLimit_surjective odd⟩

theorem selmerEquiv_ofLevel (x : S₁) :
    (D.selmerEquiv odd ((A₀).ofLevel ℚ p.val n x)).val = D.fromHn n x.val := by
  exact congrArg Subtype.val (D.fromLimit_ofLevel n odd x)

/-- The comparison on an arbitrary finite cocycle representative. -/
theorem selmerEquiv_mk (z : Z₁) (hz : (A₀).mkHn ℚ _ z ∈ (S₁)) :
    (D.selmerEquiv odd ((A₀).ofLevel ℚ p.val n ⟨_,hz⟩)).val =
      (boundaries (H₀) (𝓝)).mkQ (D.fromZn n z) := by
  exact (D.selmerEquiv_ofLevel n odd ⟨_,hz⟩).trans (D.fromHn_mk n z)

theorem fromZn_points (z : Z₁) (g : North.GQ) :
    ((D.fromZn n z).val g).val = D.globalPoints (z.val.val g) := by
  have e := congrFun (congrArg Subtype.val (D.toZ_fromZn n z)) g
  exact (D.inclusion_at _).symm.trans (congrArg D.globalPoints e)

end ECPoints.Global.RelativeVariety.Model

#print axioms ECPoints.Global.RelativeVariety.Model.vanishes_later
#print axioms ECPoints.Global.RelativeVariety.Model.selmerEquiv
#print axioms ECPoints.Global.RelativeVariety.Model.selmerEquiv_mk
#print axioms ECPoints.Global.RelativeVariety.Model.fromZn_points
