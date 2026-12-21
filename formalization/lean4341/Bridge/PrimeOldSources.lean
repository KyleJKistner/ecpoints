import Bridge.PrimeOldPrimitive
import Selmer.SwitchLifted

/-!
# The absolute local source of the finite symmetric record

For any finite recording of the rational restricted group, the
decomposition image carries the actual inertia image and arithmetic
Frobenius. The unramified reading is independently obtained from the
absolute local degree modulo the residual prime. Its normalized value
does not require a particular splitting of the global record.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open Selmer.ResidualRows
open Selmer.Frobenius

open Selmer.LocalQuotient Selmer.ActionSwitch
variable (p q : Nat.Primes)

def reading : Direction (GQp q) (ZMod p) where
  ψ g := ZHat.mod p.val ((Curve.northDegree q).d g).toAdd
  add g h := (congrArg (fun z : Multiplicative ZHat => ZHat.mod p.val z.toAdd)
    (map_mul (Curve.northDegree q).d g h)).trans (map_add (ZHat.mod p.val) _ _)

theorem reading_lc : LC₁ (𝓝) (reading p q).ψ := by
  have h := (ZHat.continuous_mod p.val).comp (continuous_toAdd.comp (Curve.northDegree q).cont)
  intro g
  exact h.continuousAt (isOpen_discrete {(reading p q).ψ g} |>.mem_nhds rfl)

theorem reading_inert (a : GQp q) (ha : a ∈ North.inertia q) : (reading p q).ψ a = 0 := by
  change ZHat.mod p.val ((Curve.northDegree q).d a).toAdd = 0
  rw [(Curve.northDegree q).trivial.mpr ha,toAdd_one,map_zero]

theorem reading_unit : (reading p q).ψ (North.frob q) = 1 := by
  change ZHat.mod p.val ((Curve.northDegree q).d (North.frob q)).toAdd = 1
  rw [(Curve.northDegree q).frob,toAdd_ofAdd,map_one]

variable (e : Embeddings) {s : Set Nat.Primes} (M : Marks s)
  {Γ : Type} [Group Γ] (π : GKS (supQ s) →* Γ)
  (onto : Surjective π) (lc : LC₁ (𝓝) π)

abbrev decomposition (v : s) := (π.comp (loc e s v.val)).range

abbrev decompositionMap (v : s) : GQp v.val →* decomposition e π v :=
  MonoidHom.rangeRestrict _

abbrev quotientSites : Sites Γ s where
  D v := decomposition e π v
  grp _ := inferInstance
  loc v := (decomposition e π v).subtype
  fr v := decompositionMap e π v (North.frob v.val)
  inertia v := (North.inertia v.val).map (decompositionMap e π v)
  q₀ := M.q₀
  q₁ := M.q₁
  distinct := M.distinct

include lc in
theorem decomposition_lc (v : s) : LC₁ (𝓝) (decompositionMap e π v) := by
  intro g
  exact ((continuous_loc e s v.val).continuousAt.eventually (lc _)).mono fun _ h =>
    Subtype.ext h

local notation "A" => quotientSites e M π

abbrev localSource (v : s) :
    Source (ZMod p) ((A).D v) ((A).inertia v) ((A).fr v) where
  D := GQp v.val
  N := 𝓝
  inertia := North.inertia v.val
  fr := North.frob v.val
  dense := (Curve.northDegree v.val).generates
  π := decompositionMap e π v
  onto := MonoidHom.rangeRestrict_surjective _
  continuous := decomposition_lc e π lc v
  image := rfl
  frob := rfl
  y := reading p v.val
  lc := reading_lc p v.val
  inert := reading_inert p v.val
  unit := reading_unit p v.val

abbrev sources : Sources (ZMod p) (A) (𝓝 : GKS (supQ s) → Filter (GKS (supQ s))) where
  source := localSource p e M π lc
  loc v := loc e s v.val
  π := π
  onto := onto
  gl := lc
  square _ _ := rfl

theorem original_sites : (sources p e M π onto lc).full = sites e M := rfl

theorem original_filters :
    HEq (sources p e M π onto lc).O (fun v : s => (𝓝 : GQp v.val → Filter (GQp v.val))) := HEq.rfl

theorem original_frob (v : s) :
    (A).σ v = π (loc e s v.val (North.frob v.val)) := rfl

end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.sources
#print axioms ECPoints.Global.Prime.Excision.original_sites
#print axioms ECPoints.Global.Prime.Excision.original_filters
