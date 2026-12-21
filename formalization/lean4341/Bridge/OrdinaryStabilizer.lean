import Bridge.SylowFlag

/-!
# Stabilizer tests for a single scalar field

Let X be a transitive finite Γ-set with distinguished stabilizer U.
At v, use the subgroup of D_v stabilizing x ∈ X and conjugate it
into U. The two inputs below are entirely on the trivial module over U.
Testing all x avoids any need to choose compatible orbit representatives.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

namespace ECPoints.Global.PermutationTest
open OAI.NumberTheory.Transcendence Arith Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {Γ X S : Type} [Group Γ] [TopologicalSpace Γ] [MulAction Γ X]
  {U : Subgroup Γ} (A : Sites Γ S) (o : Orbit U X)

abbrev stab (v : S) (x : X) : Subgroup (A.D v) :=
  (MulAction.stabilizer Γ x).comap (A.loc v)

omit [TopologicalSpace Γ] in
theorem stable (v : S) (x : X) (g : stab A v x) : (A.loc v g.val)⁻¹ • x = x :=
  inv_smul_eq_iff.mpr (show x = A.loc v g.val • x from Eq.symm g.property)

/-- The homomorphism attached to one local embedding. -/
def theta (v : S) (x : X) : stab A v x →* U where
  toFun g := o.r (A.loc v g.val) x
  map_one' := by
    apply Subtype.ext
    simp [Orbit.r]
  map_mul' g h := by
    rw [Subgroup.coe_mul,map_mul,o.r_mul,stable A v x g]

theorem theta_val (v : S) (x : X) (g : stab A v x) :
    (theta A o v x g).val = (o.t x)⁻¹ * A.loc v g.val * o.t x := by
  change (o.t x)⁻¹ * A.loc v g.val * o.t ((A.loc v g.val)⁻¹ • x) = _
  rw [stable]

variable [∀ v, TopologicalSpace (A.D v)]

theorem continuous_theta [IsTopologicalGroup Γ] (v : S) (x : X)
    (hc : Continuous (A.loc v)) : Continuous (theta A o v x) :=
  (o.cont_r x).comp (hc.comp continuous_subtype_val)

variable {p : Nat.Primes}
local notation "k" => ZMod p

/-- A continuous scalar primitive after pullback. -/
def ExactAt {H : Type} [Group H] [TopologicalSpace H] (r : H →* U)
    (z : LocalCoh.Z2 (scalar p U)) : Prop :=
  ∃ b : H → k, IsLocallyConstant b ∧ ∀ g h, b h - b (g*h) + b g = z.val (r g) (r h)

theorem ExactAt.pull {H L : Type} [Group H] [Group L] [TopologicalSpace H] [TopologicalSpace L]
    {r : H →* U} {z : LocalCoh.Z2 (scalar p U)} (h : ExactAt r z)
    (l : L →* H) (hc : Continuous l) : ExactAt (r.comp l) z := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨b ∘ l,hb.comp_continuous hc,fun u v => by
    rw [comp_apply,comp_apply,comp_apply,map_mul]
    exact he _ _⟩

/-- Arithmetic input in degree two. -/
def ScalarTwo (p : Nat.Primes) : Prop :=
  ∀ z : LocalCoh.Z2 (scalar p U),
    (∀ v x, ExactAt (theta A o v x) z) → LocalCoh.cls (scalar p U) z = 0

/-- Arithmetic input in degree one. W will be units modulo p-th powers. -/
def Detect {W : Type} [AddCommGroup W] [Module k W]
    (F : W →ₗ[k] LocalCoh.Z (scalar p U)) : Prop :=
  ∀ a, (∀ v x g, (F a).val (theta A o v x g) = 0) → a = 0

end ECPoints.Global.PermutationTest

#print axioms ECPoints.Global.PermutationTest.ExactAt.pull
