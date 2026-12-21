import Bridge.PrimeHistoryBound

/-!
# The sampling field attached to an old recording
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

variable {Γ : Type} [Group Γ] {π₀ : GKS (supQ s) →* Γ} (B : Model π₀)

theorem subgroup :
    GK B.K = π₀.ker.comap (Detection.pi s) := by
  ext g
  change Detection.bottom g ∈ GKrel Bottom B.K ↔ _
  rw [B.eq]
  rfl

theorem normal : (GK B.K).Normal := by
  rw [subgroup]
  infer_instance

theorem field_degree :
    finrank ℚ B.K = Nat.card Γ := by
  rw [← index_GK,subgroup,Subgroup.index_comap_of_surjective _ (Detection.pi_surjective s),
    Subgroup.index_ker,MonoidHom.range_eq_top.mpr B.sur,Subgroup.card_top]

theorem unramified (q : Nat.Primes) (hq : q ∉ s)
    (i : qbar →+* Qpbar q) (g : GQp q) (hg : g ∈ North.inertia q) :
    resQ i g ∈ GK B.K := by
  rw [subgroup]
  change π₀ (Detection.pi s (resQ i g)) = 1
  rw [Curve.local_inertia_eq] at hg
  have h : finPlace Bottom i ∉ Detection.support Bottom s :=
    fun hx => hq ((Detection.support_finPlace Bottom i).mp hx)
  rw [Detection.pi_inertia i h hg,map_one]

theorem contains_roots (hp : p ∈ s)
    (scale : ∀ g h, π₀ g = π₀ h → character hp g = character hp h) :
    (tateRoot p.val : ℂ) ∈ B.K := by
  apply (B.mem _).mpr
  intro g hg
  have he : (modCyc p g).val = 1 :=
    (scale (Detection.pi s g) 1 (hg.trans (map_one _).symm)).trans (map_one _)
  change g (tateChar p 1) = tateChar p 1
  rw [gal_tateChar,he,one_mul]

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.field_degree
#print axioms ECPoints.Global.Prime.Excision.History.unramified
#print axioms ECPoints.Global.Prime.Excision.History.contains_roots
