import Bridge.FiniteChart
import Selmer.GeoRankPlace

/-!
# Constructing a geometric site from finite orthogonality

The chosen positive terms, chart, divisible local condition and rank
all use the same geometric tower and its diagonal decomposition.
-/
set_option autoImplicit false
noncomputable section
namespace ECPoints.Global.FiniteChart
open Selmer Filter Primitive Bar ContinuousFibre KummerControl KummerPreimage ResidualRows
open Selmer.WeilLocal
open Module (Basis)

set_option maxHeartbeats 570000
set_option maxRecDepth 6000

open Matrix SwitchRing Frame Boundary Normalize
variable {r : ℕ}
variable {J k : Type} [CommRing J] [StarRing J] [Field k] [StarRing k] [TrivialStar k]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)
  (a : Γ →* Matrix Two Two J) (ν : Γ →* Switches ι p) (d : Γ →* J)
  [Finite k] {S : Type*} {A : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (Q : FixedDiagram A N O (reduce a (C.fJ m)) ν)
  (G : Diagram A (action a C.ρ) N O)
  {E : Type} [AddCommGroup E] [Module C.order E] {geom : Γ →* AddMonoid.End E}
  (D : C.Geometric geom N Two) (e : (Two → J) ≃ₗ[J] D.T)
  (act : ∀ g x, e (a g *ᵥ x) = D.action g (e x))
  (v : S) (X : LocalChart C geom (A.loc v) (O v) r)

local notation "Z" => chartDecomposition (A := A) (O := O) C a D e act v X
local notation "q" => Tower.Place.localLevel (atResidue C a) (A.loc v)
local notation "H" => Tower.Place.localLevel (atLevel C a ν m) (A.loc v)
local notation "P" => X.points D e a act
local notation "c" => D.frameAt_compatible e a act
local notation "digits" => C.digits (C.prime D.prime D.size)
local notation "δ" => transition C hm a ν d (C.prime D.prime D.size)
local notation "σ" => scalar (Switches ι p)
local notation "ι₀" => embed (Switches ι p)
local notation "j" => A.loc v
def site (fixed : ∀ g, ν ((j) g) = 1)
  (h : At (X.place D e a act).localTower (form J) (d.comp (j)) m (C.fJ m))
  (base : Q.base.pos v = (Z).positive (H))
  (res : G.pos v = (Z).positive (q))
 : ComputedSite C hm a ν d Q G D e act v (if r = p then 1 else 0) := by
  letI := (P).v.localTower.finiteFirst (X.lattice D.prime)
    (X.ramified D e a act) (one_lt_irreducible D.prime)
  let Y := (P).data (c) (digits)
  refine ⟨Y.infinite,?_,?_,?_,?_⟩
  · rw [base]
    exact AtTower.geometric (P) D.complete C.uniformizer
  · exact Y.divisible (H) (((geometricLayers (c) (atLevel C a ν m)
      (atResidue C a)).seq).restrict (j))
      ((P).v.identify (c) (atLevel C a ν m)) hm
  · rw [constant_source Q v fixed,base,res]
    have kill : (H).ρ (C.π ^ m) = 0 := (C.ker m _).mpr (dvd_refl _)
    have eq : ∀ g x, (ι₀) (((specialized (reduce a (C.fJ m)) ν 1).comp (j)) g x) =
        ((universal (reduce a (C.fJ m)) ν).comp (j)) g ((ι₀) x) :=
      fun g => embed_action ((j) g) (fixed g)
    let U := Coeff.constant (H) kill (σ) (ι₀)
      (fun t x => (mapVector (ι := Two) (σ)).map_smulₛₗ t x) eq
    rw [← U.constant_positive (Z).lifts (Z).source (Z).target (H) (ι₀)
      (fun _ => rfl) (Or.inl eq)]
    exact h.chart ((P).v.localTower.mem_integral Y.digits Y.compat) (Z).lifts U
      (σ) (lift_pair (m := m) C a ν) (fun _ => rfl) (Z).source (Z).target
      (q) (Wild.residue_zero (q)) (square C hm a ν) (MixedModel.localize (δ) (j))
      (C.switches_nil D.prime ι hm) (Z).minimal
  · exact (chartPositiveRank C a G D e act v X res).symm.le

end ECPoints.Global.FiniteChart

#print axioms ECPoints.Global.FiniteChart.site
