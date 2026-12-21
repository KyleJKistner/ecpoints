import Bridge.PrimeBasisTransfer
import Bridge.PrimeOldDescent
import Bridge.PrimeMarkedDirection
import Bridge.NorthVanishing

/-!
# Inflation and descent at the omitted quiet sites

The residual action is compared with the actual local representation
only at the fixed North embeddings. Arbitrary shifts are permitted.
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
open Selmer.KummerAction Selmer.OldPrimes
open ECPoints.Curve ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open scoped ECPoints.Tate

open Selmer.Bar
open Marked.FieldModel

theorem conjugate_principal {Γ Λ k W : Type*} [Group Γ] [Group Λ] [Field k]
    [AddCommGroup W] [Module k W] {μ : Γ →* Module.End k W} {v : Γ → W}
    (h : d1 μ v = 0) (a : Γ) (r l : Λ →* Γ)
    (eq : ∀ g, l g = a⁻¹ * r g * a)
    (x : W) (hx : d0 (μ.comp r) x = v ∘ r) :
    d0 (μ.comp l) (μ a⁻¹ (x + v a)) = v ∘ l := by
  have hd (g j : Γ) : v (g*j) = v g + μ g (v j) := by
    have h₀ := congrFun (congrFun h g) j
    change μ g (v j) - v (g*j) + v g = 0 at h₀
    exact (sub_eq_zero.mp (show μ g (v j) + v g - v (g*j) = 0 by
      rw [← sub_add_eq_add_sub,h₀])).symm.trans (add_comm _ _)
  funext g
  have e : a * l g = r g * a := by rw [eq,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  have he := congrArg v e
  rw [hd,hd] at he
  have hx' : v (r g) = μ (r g) x - x := (congrFun hx g).symm
  rw [hx'] at he
  apply (show Injective (μ a) from
    (show LeftInverse (μ a⁻¹) (μ a) from fun y => by
      rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]).injective)
  rw [d0,comp_apply,MonoidHom.comp_apply,map_sub,← Module.End.mul_apply,← map_mul,e,
    map_mul,Module.End.mul_apply,← Module.End.mul_apply (μ a),← map_mul,mul_inv_cancel,
    map_one,Module.End.one_apply,map_add]
  rw [← add_left_cancel_iff (a := v a),he]
  abel

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (odd : 2 < p.val)
  (e : Embeddings) {s t : Set Nat.Primes} {q : Nat.Primes}
  {ν : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  (atPrime : ∀ v : Nat.Primes, ν.comp (loc point t v) = localRep E p v)

include odd atPrime in
theorem quiet_coboundary (quiet : Quiet E p q) (z : GKS (supQ t) → Leaf p)
    (lc : LC₁ (𝓝) z) (dz : d1 ν z = 0) :
    ∃ x, d0 (ν.comp (loc e t q)) x = z ∘ loc e t q := by
  have clo : d1 (ν.comp (loc point t q)) (z ∘ loc point t q) = 0 := by
    funext g h
    rw [d1,comp_apply,comp_apply,comp_apply,map_mul]
    exact congrFun (congrFun dz _) _
  rw [atPrime] at clo
  have lc' : LC₁ (𝓝) (z ∘ loc point t q) :=
    fun _ => (continuous_loc point t q).continuousAt.eventually (lc _)
  obtain ⟨w,hw,_⟩ := quiet_primitive E p odd quiet _ lc' clo
  rw [← atPrime] at hw
  exact ⟨_,conjugate_principal dz _ _ _ (loc_conj e t q) w hw⟩

private theorem image_up {Γ Λ Δ k W : Type*} [Group Γ] [Group Λ] [Group Δ]
    [Field k] [AddCommGroup W] [Module k W]
    (μ : Γ →* Module.End k W) (π : Λ →* Γ) {l : Δ →* Γ} {r : Δ →* Λ}
    (eq : π.comp r = l) {U V : Submodule k (Δ → W)} (h : U = V) (z : Γ → W)
    (hz : z ∘ l ∈ U ⊔ LinearMap.range (ResidualRows.principal (μ.comp l))) :
    (z ∘ π) ∘ r ∈ V ⊔ LinearMap.range (ResidualRows.principal ((μ.comp π).comp r)) := by
  subst l V
  exact hz

variable (M : Marks s) (L : Marks t) (i : s ⊆ t)
  {μ : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  (G : Diagram (sites e L) ν (𝓝) (fun _ => 𝓝))
  (eq : ν = μ.comp (project i))
  (quiet : ∀ q ∈ t, q ∉ s → Quiet E p q)

include odd atPrime quiet in
theorem inflate_quiet (z : selmerCycles (restrict e M L i G eq)) :
    z.val ∘ project i ∈ selmerCycles G := by
  subst ν
  have hz : LC₁ (𝓝) (z.val ∘ project i) :=
    fun _ => (projection_quotient (includePlaces i)).continuous.continuousAt.eventually (z.property.1 _)
  have dz : d1 (μ.comp (project i)) (z.val ∘ project i) = 0 := by
    funext g h
    rw [d1,comp_apply,comp_apply,comp_apply,map_mul]
    exact congrFun (congrFun z.property.2.1 _) _
  refine ⟨hz,dz,?_⟩
  intro v
  by_cases hv : v.val ∈ s
  · let w : s := ⟨v.val,hv⟩
    exact image_up μ (project i) (project_loc e i v.val)
      (restrict_first e M L i G (μ := μ) rfl w) z.val (z.property.2.2 w)
  · obtain ⟨x,hx⟩ := quiet_coboundary E p odd e atPrime (quiet v.val v.property hv) _ hz dz
    exact Submodule.mem_sup_right ⟨x,hx⟩

variable {d : Type*} [Fintype d] [DecidableEq d]

include odd atPrime quiet in
theorem basis_quiet (silent : ∀ v : t, v.val ∉ s → (G.pos v).u1 = ⊥)
    (b : Basis d (ZMod p) (GlobalSelmer G))
    (y : (d → ZMod p) →ₗ[ZMod p] (GKS (supQ s) → Leaf p))
    (reps : ∀ j, ∃ z : selmerCycles G,
      z.val = y (Pi.single j 1) ∘ project i ∧ classOfGlobal G z = b j) :
    GlobalBasis (restrict e M L i G eq) y :=
  basis_transfer (restrict_descent e M L i G eq silent)
    (inflate_quiet E p odd e atPrime M L i G eq quiet) b y reps

end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.conjugate_principal
#print axioms ECPoints.Global.Prime.Excision.quiet_coboundary
#print axioms ECPoints.Global.Prime.Excision.basis_quiet
