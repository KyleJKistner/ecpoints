import Bridge.PrimeMarkedPlaces
import Bridge.PrimeOldOrigin

/-!
# Old Kummer corrections before selecting any new primes

Descend the signed rational radicals to the old group. No recording
of future Frobenius elements enters this definition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.History
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

open Selmer.Bar Selmer.Frobenius
open ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision.Marked Marked.FieldModel

variable (hp : p ∈ s)
local notation "G" => GKS (supQ s)
local notation "π₀" => QuotientGroup.mk' (ramKernel (supQ s))

include hp in
private theorem well_defined (q : s) (g h : GK Bottom) (e : π₀ g = π₀ h) :
    Kummer.cocycle p.val (primeUnit q.val) g = Kummer.cocycle p.val (primeUnit q.val) h := by
  have hm : g⁻¹ * h ∈ ramKernel (supQ s) := QuotientGroup.eq.mp e
  have hfix : g.val.symm (h.val (radical p q.val)) = radical p q.val := ram_radical hp q hm
  apply injective_tateChar p
  rw [Kummer.char_eq,Kummer.char_eq,CFT.Kummer.value,CFT.Kummer.value]
  exact congrArg (· / radical p q.val) (g.val.symm_apply_eq.mp hfix).symm

def κ (q : s) : G → ZMod p :=
  Quotient.lift (fun g => -Kummer.cocycle p.val (primeUnit q.val) g)
    fun g h e => congrArg Neg.neg (well_defined hp q g h (Quotient.sound e))

theorem κ_mk (q : s) (g : GK Bottom) : κ hp q (π₀ g) =
    -Kummer.cocycle p.val (primeUnit q.val) g := rfl

theorem κ_mul (q : s) (g h : G) :
    κ hp q (g*h) = κ hp q g + character hp g * κ hp q h := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel (supQ s)) g
  obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel (supQ s)) h
  rw [← map_mul,κ_mk,κ_mk,κ_mk]
  have eq := congrFun (congrFun (Kummer.closed p.val (primeUnit q.val)) g) h
  simp only [s1,Pi.zero_apply] at eq
  change -_ = -_ + tateLine Bottom p g * -_
  linear_combination eq

theorem κ_lc (q : s) : LC₁ (𝓝) (κ hp q) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mp
  intro V
  rw [← (QuotientGroup.isQuotientMap_mk (ramKernel (supQ s))).isOpen_preimage]
  exact (((IsLocallyConstant.iff_eventually_eq _).mpr
    (Kummer.lc p.val (primeUnit q.val))).comp Neg.neg) V

theorem κ_project (i : s ⊆ t) (q : s) (g : GKS (supQ t)) :
    κ hp q (project i g) = κ (i hp) (old i q) g := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (ramKernel (supQ t)) g
  have he : project i (QuotientGroup.mk' (ramKernel (supQ t)) g) = π₀ g :=
    DFunLike.congr_fun (Arithmetic.projection_mk (Arithmetic.includePlaces i)) g
  rw [he,κ_mk,κ_mk]
  rfl

theorem κ_local (q : s) (g : GQp q.val) :
    κ hp q (loc point s q.val g) = -kummer point p q.val g :=
  κ_mk hp q (atQ q.val (point q.val) g)

theorem κ_off (q v : s) (hq : p.val ∣ q.val.val - 1) (ne : v ≠ q)
    (g : GQp q.val) (hg : g ∈ North.inertia q.val) :
    κ hp v (loc point s q.val g) = 0 := by
  let a : localGal Bottom (point q.val) := ⟨g,by rw [localGal_bot]; trivial⟩
  have h : ¬ q.val.val ∣ v.val.val := by
    intro hv
    exact ne (Subtype.ext (Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq q.val.property v.val.property).mp hv).symm))
  have hu : ‖point q.val (inclQbar Bottom (primeUnit v.val))‖ = 1 := by
    change ‖point q.val (inclQbar Bottom (v.val.val : Bottom))‖ = 1
    rw [map_natCast,map_natCast]
    exact North.norm_nat_unit q.val h
  rw [Curve.local_inertia_eq] at hg
  exact (κ_mk hp v (atQ q.val (point q.val) g)).trans
    (neg_eq_zero.mpr (Kummer.trivial_of_unit p.val _ (point q.val) (Mark.away hq) hu a hg))

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.κ_mul
#print axioms ECPoints.Global.Prime.Excision.History.κ_lc
#print axioms ECPoints.Global.Prime.Excision.History.κ_project
