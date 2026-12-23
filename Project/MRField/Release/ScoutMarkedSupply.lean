import MRField.Release.ScoutMarkedOmit

/-!
# Arbitrary moving places in their original markings

Only distinctness of the underlying places is needed. In particular
a moving place can be one of the auxiliary clearing primes. The
result uses the original fixed set and the actual decomposition groups.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
namespace MRScout.Residual
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh Arith.Idele
open ECPoints.Global ECPoints.Global.Procyclic ECPoints.Global.Procyclic.Defect
open Selmer Selmer.Primitive Selmer.Bar Filter Topology Function Module
open Multiplicative NumberField
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {S U : Set (FinPlace K)} {s : Set Nat.Primes}
local notation "k" => ZMod p
local notation "π" => QuotientGroup.mk' (ramKernel U)
local notation "V" => Detection.support K s

variable {B : IntermediateField ℚ ℂ} [NumberField B] (h : B ≤ K)
    {H : Type} [AddCommGroup H] [Module (ZMod p) H] [FiniteDimensional (ZMod p) H]
    (a : GK B →* H ≃ₗ[ZMod p] H)
local notation "D" => Dual k H
open Orbits

variable [(GKrel B K).Normal] (fix : ∀ g, tateLine K p g = 1)

include fix in
theorem marked {E : Set (FinPlace B)} (he : E.Finite) :
    letI := incAlg h
    ∀ ρ : Gal(K/B) →* H ≃ₗ[k] H,
    ∃ C : ℕ, ∀ J : Finset Point, Set.InjOn (site B) J →
      ∃ W : Submodule k (GK B → D),
        usable h (restrictRel h) ρ E (site B '' (J : Set Point)) W ∧
        ∑ v ∈ J, finrank k (localFixed (ρ.comp (restrictRel h)) v) ≤ finrank k W + C := by
  let _ := incAlg h
  intro ρ
  obtain ⟨s,C,hs,_,hE,more⟩ := uniform h fix he ρ
  let A := Detection.support B s
  let f : Point → ℕ := fun v => finrank k (localFixed (ρ.comp (restrictRel h)) v)
  refine ⟨C + Nat.card A * finrank k H,fun J uniq => ?_⟩
  obtain ⟨P,_,m,sub,disj,at_site,weight⟩ :=
    filter_places A (Detection.support_finite B hs) J uniq
  let R : ∀ v : P, FinPlace.Above (inc h) v.val := fun v =>
    ⟨finPlace K (m v).2,(comap_finPlace _ h).trans (at_site v)⟩
  obtain ⟨F,W,hF,good,bound⟩ := more P disj R
  refine ⟨W,change_support h (restrictRel h) ρ hE sub good,?_⟩
  have comp : ∑ v : P, f (m v) ≤ ∑ v : P, finrank k (LinearMap.ker (difference ρ (F v))) :=
    Finset.sum_le_sum fun v _ => comparison h (m v) ρ (F v) (hF v)
  have total := weight f (finrank k H) (fun _ => Submodule.finrank_le _)
  change ∑ v ∈ J, f v ≤ _
  exact total.trans ((Nat.add_le_add_right (comp.trans bound) _).trans_eq (Nat.add_assoc _ _ _))

end MRScout.Residual
#print axioms MRScout.Residual.marked
