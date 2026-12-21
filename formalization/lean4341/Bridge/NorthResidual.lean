import Bridge.NorthQuotient
import Bridge.UnramifiedRecord

/-!
# The actual residual plane on the rational restricted Galois group

Global classes use one curve lattice. The local coefficient map at v
is the value of its representation on the change of embedding at v.
This also keeps the scalar multiplier in the alternating form explicit.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve Selmer
open scoped Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s : Set Nat.Primes}
local notation "S" => supQ s
local notation "k" => ZMod p
local notation "V" => Leaf p

lemma residual_lc : IsLocallyConstant (Curve.residual E p) :=
  (Record.residual_lc E p).comp Units.val

abbrev Allowed (s : Set Nat.Primes) := Unramified s (Curve.residual E p)

theorem allowed_exists :
    ∃ s : Set Nat.Primes, s.Finite ∧ p ∈ s ∧ Allowed E p s := by
  obtain ⟨t,hp,ht⟩ := Record.fixed_support E p
  exact ⟨t,t.finite_toSet,hp,ht⟩

theorem allowed_good (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q) :
    Allowed E p s :=
  fun q hq _ hi => Record.residual_unram E p q (fun h => hq (h ▸ hp)) (good q hq) hi

variable (hs : Allowed E p s)

def action : Representation k (GKS (S)) (V) := factor (Curve.residual E p) (residual_lc E p) hs

theorem action_lc : IsLocallyConstant (action E p hs) :=
  factor_lc (Curve.residual E p) (residual_lc E p) hs

theorem action_π (g : North.GQ) : action E p hs (π s g) = Curve.residual E p g :=
  factor_π (Curve.residual E p) (residual_lc E p) hs g

theorem action_comp : (action E p hs).comp (π s) = Curve.residual E p :=
  factor_comp (Curve.residual E p) (residual_lc E p) hs

theorem action_fixed (hi : (Curve.residual E p).IsIrreducible) (x : V)
    (h : ∀ g, action E p hs g x = x) : x = 0 := by
  apply Curve.fixed_zero E p hi x
  intro g
  rw [← action_π E p hs]
  exact h _

theorem action_dim : Module.finrank k (V) = 2 := by
  let b : Coordinates p := LinearEquiv.finTwoArrow _ _
  rw [b.finrank_eq,Module.finrank_prod,Module.finrank_self]

variable (b : Coordinates p) (hp : p ∈ s)

include hp in
lemma away (v : FinPlace Bottom) (hv : v ∉ S) : ¬v.resPrime.val ∣ p.val :=
  Detection.away (K := Bottom) (p := p.val) hp v hv

theorem action_det (g : GKS (S)) :
    LinearMap.det (action E p hs g) = quotientTate (S) p (away p hp) g := by
  obtain ⟨g,rfl⟩ := π_surjective s g
  rw [action_π,Curve.residual_det,π_tate]

lemma residual_volume (g : North.GQ) (x y : V) :
    (volume p b).pair (Curve.residual E p g x) (Curve.residual E p g y) =
      (North.cycl₁ p g).val * (volume p b).pair x y := by
  have h := ResidualImage.area (plane E p b g) (b x) (b y)
  rw [plane_det,plane_apply,plane_apply,b.symm_apply_apply,b.symm_apply_apply] at h
  exact h

theorem action_sim (g : GKS (S)) (x y : V) :
    (volume p b).pair (action E p hs g x) (action E p hs g y) =
      quotientTate (S) p (away p hp) g * (volume p b).pair x y := by
  obtain ⟨g,rfl⟩ := π_surjective s g
  rw [action_π,π_tate,residual_volume]


variable (v : FinPlace Bottom)

local notation "gq" => localGal Bottom (pointAt v)
local notation "u" => quotientLoc (S) (pointAt v)
local notation "q" => v.resPrime

def changePoint : V ≃ₗ[k] V :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ ((Curve.residual E p).asGroupHom (atPlace v))

lemma changePoint_apply (x : V) :
    changePoint E p v x = Curve.residual E p (atPlace v) x := rfl

lemma changePoint_symm (x : V) :
    (changePoint E p v).symm x = Curve.residual E p (atPlace v)⁻¹ x := rfl

lemma changePoint_volume (x y : V) :
    (volume p b).pair (changePoint E p v x) (changePoint E p v y) =
      (North.cycl₁ p (atPlace v)).val * (volume p b).pair x y :=
  residual_volume E p b _ _ _

lemma action_local (j : gq) :
    action E p hs (u j) =
      Curve.residual E p ((atPlace v)⁻¹ * North.loc q (identify v j) * atPlace v) :=
  factor_site _ _ hs v j

theorem changePoint_action (j : gq) (x : V) :
    changePoint E p v (action E p hs (u j) x) =
      localRep E p q (identify v j) (changePoint E p v x) := by
  rw [changePoint_apply,action_local,← Module.End.mul_apply,← map_mul,
    ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,map_mul,Module.End.mul_apply]
  rfl

theorem changePoint_scalar (j : gq) :
    quotientTate (S) p (away p hp) (u j) = localScalar p q (identify v j) := by
  rw [← π_site,π_tate,map_mul,map_mul,map_inv,mul_comm _ (North.cycl₁ p (atPlace v)),
    ← mul_assoc,mul_inv_cancel,one_mul]
  rfl

theorem action_via (j : North.GLoc q) :
    action E p hs (quotientLoc (S) (point q) ((localIso q (point q)).symm j)) =
      localRep E p q j := by
  rw [← π_via,action_π]
  rfl

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.allowed_exists
#print axioms ECPoints.Global.NorthBridge.action_π
#print axioms ECPoints.Global.NorthBridge.action_sim
#print axioms ECPoints.Global.NorthBridge.changePoint_action
#print axioms ECPoints.Global.NorthBridge.changePoint_scalar
