import MRField.Release.ScoutDualUniform

/-!
# Compare the local fixed space at a mark to the orbit input

The image of the decomposition group contains arithmetic Frobenius.
The inclusion in that direction already gives the desired inequality.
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

abbrev Point := Σ r : Nat.Primes, qbar →+* Qpbar r.val

variable (B) in
abbrev site (v : Point) : FinPlace B := finPlace B v.2

def localFixed (v : Point) : Submodule k H where
  carrier := { x | ∀ g ∈ decompAt B v.2, a g x = x }
  zero_mem' := fun g _ => map_zero (a g)
  add_mem' := fun {x y} hx hy g hg => by rw [map_add,hx g hg,hy g hg]
  smul_mem' := fun c x hx g hg => by rw [map_smul,hx g hg]

variable [(GKrel B K).Normal]

theorem comparison (v : Point) :
    letI := incAlg h
    ∀ (ρ : Gal(K/B) →* H ≃ₗ[k] H) (F : Gal(K/B)),
    IsArithFrobAt (𝓞 B) F (finPlace K v.2).asIdeal →
    finrank k (localFixed (ρ.comp (restrictRel h)) v) ≤
      finrank k (LinearMap.ker (difference ρ F)) := by
  let _ := incAlg h
  let _ : IsGalois B K := galoisRel h
  intro ρ F hf
  have mem : F ∈ (decompAt B v.2).map (restrictRel h) := by
    rw [map_restrictRel_decompAt]
    exact FinPlace.mem_stabilizer_of_isArithFrobAt hf
  obtain ⟨g,hg,rfl⟩ := mem
  apply Submodule.finrank_mono
  intro x hx
  apply LinearMap.mem_ker.mpr
  exact sub_eq_zero.mpr (hx g hg)

variable {Γ : Type} [Group Γ] (q : GK B →* Γ) (ρ : Γ →* H ≃ₗ[ZMod p] H)

omit [NumberField K] [FiniteDimensional (ZMod p) H] [(GKrel B K).Normal] in
theorem change_support {E A P Q : Set (FinPlace B)} {W : Submodule k (GK B → D)}
    (e : E ⊆ A) (i : P ⊆ Q) (u : usable h q ρ A P W) :
    usable h q ρ E Q W := by
  refine ⟨u.1,u.2.1,u.2.2.1,fun z hz v hv => u.2.2.2.1 z hz v (e hv),?_⟩
  intro z hz v _ hv g hg
  by_cases ha : v ∈ A
  · exact u.2.2.2.1 z hz v ha g (inertiaAt_le_decompAt _ _ hg)
  exact u.2.2.2.2 z hz v ha (fun m => hv (i m)) g hg

end MRScout.Residual
#print axioms MRScout.Residual.Point
#print axioms MRScout.Residual.site
#print axioms MRScout.Residual.localFixed
#print axioms MRScout.Residual.comparison
#print axioms MRScout.Residual.change_support
