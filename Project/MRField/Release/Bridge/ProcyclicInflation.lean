import MRField.Release.Bridge.ProcyclicSupported
import MRField.Release.Bridge.ProcyclicGlobal

/-!
# A global Kummer representative after inflation from GKS

The symbol representing the inflated class and the test character need
not descend separately to GKS. Their cup is cohomologous to the inflation
on the full absolute Galois group. No class group assumption is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
namespace ECPoints.Global.Procyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Function Filter Selmer Selmer.Bar Selmer.Primitive
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (y : GK K →* Multiplicative (ZMod p))
  (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) {z : GKS S → GKS S → ZMod p}

local notation "π" => QuotientGroup.mk' (ramKernel S)

theorem inflation_solvable (hz : LC₂ (𝓝) z) (hd : s2 (quotientTate S p away) z = 0)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) (hv : finPlace K ι ∉ S) :
    SolvableAt (K := K) (fun g h => z (π g) (π h)) ι := by
  obtain ⟨b,hb,db,_⟩ := scalar_primitive S ι (quotientTate_lc S away) hz hd hv
  exact ⟨b,hb,db⟩

/-- Detecting the support at just the chosen embedding per place. -/
theorem inflation_cup_pointAt (odd : 2 < p) (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (test : ∀ v ∈ S, y.comp (resK K (pointAt v)) ≠ 1)
    (hz : LC₂ (𝓝) z) (hd : s2 (quotientTate S p away) z = 0) :
    ∃ (a : Kˣ) (b : GK K → ZMod p), LC₁ (𝓝) b ∧
      s1 (tateLine K p) b = fun g h => z (π g) (π h) - Kummer.cocycle p a g * (y h).toAdd := by
  have C := (scalar_cycle (quotientTate_lc S away) hz hd).pull π QuotientGroup.continuous_mk
  exact supported_cup_pointAt S y odd hy sur test C.lc C.cocycle
    (fun v hv => inflation_solvable S away hz hd (pointAt v) (by rwa [finPlace_pointAt]))

/-- A single symbol on the absolute group for a GKS representative. -/
theorem inflation_cup (odd : 2 < p) (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (test : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ),
      finPlace K ι ∈ S → y.comp (resK K ι) ≠ 1)
    (hz : LC₂ (𝓝) z) (hd : s2 (quotientTate S p away) z = 0) :
    ∃ (a : Kˣ) (b : GK K → ZMod p), LC₁ (𝓝) b ∧
      s1 (tateLine K p) b = fun g h => z (π g) (π h) - Kummer.cocycle p a g * (y h).toAdd :=
  inflation_cup_pointAt S y away odd hy sur
    (fun v hv => test _ (pointAt v) (by rwa [finPlace_pointAt])) hz hd

/-- A direct entry point on ScalarRealization.cycles. -/
theorem inflation_cycle (odd : 2 < p) (hy : LC₁ (𝓝) y) (sur : Surjective y)
    (test : ∀ v ∈ S, y.comp (resK K (pointAt v)) ≠ 1)
    (w : ScalarRealization.cycles (quotientTate S p away) (𝓝)) :
    ∃ (a : Kˣ) (b : GK K → ZMod p), LC₁ (𝓝) b ∧
      s1 (tateLine K p) b = fun g h => w.val (π g) (π h) - Kummer.cocycle p a g * (y h).toAdd := by
  obtain ⟨hz,hd⟩ := ScalarRealization.mem_cycles.mp w.property
  exact inflation_cup_pointAt S y away odd hy sur test hz hd

end ECPoints.Global.Procyclic
#print axioms ECPoints.Global.Procyclic.inflation_cup_pointAt
#print axioms ECPoints.Global.Procyclic.inflation_cup
#print axioms ECPoints.Global.Procyclic.inflation_cycle
