import Bridge.OrdinaryRank
import Bridge.OrdinaryOne
import Bridge.OrdinaryTwo

/-!
# Scalar stabilizer tests imply both ordinary inputs

Every local orbit contributes, including those not meeting the base point.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8100

namespace ECPoints.Global.PermutationTest
open OAI.NumberTheory.Transcendence Arith Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {Γ X S : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [MulAction Γ X] [Fintype X] [Fintype S] {U : Subgroup Γ}
  (A : Sites Γ S) [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  (o : Orbit U X) {p : Nat.Primes}
local notation "k" => ZMod p
local notation "μ" => scalar p Γ
local notation "ν" => permute μ X

variable (G : Diagram A (permute (scalar p Γ) X) (𝓝) (fun _ => 𝓝))

structure Tests (p : Nat.Primes) : Prop where
  two : ScalarTwo A o p
  one : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod p) W)
      (F : W →ₗ[ZMod p] LocalCoh.Z (scalar p U)),
    2 * count A X + Nat.card X ≤ 2 * finrank (ZMod p) W ∧ Detect A o F

variable (ℓ : S → Nat.Primes) (b : ∀ v, Local.FieldBase p (ℓ v) (A.D v))
  {χ : Γ →* ZMod p} (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)

include agree in
theorem ordinary (scalar_fix : ∀ g : U, χ g.val = 1)
    (deg : ∑ v, (b v).deg = 1)
    (zero : ∀ v, D (b v).deg ((ν).comp (A.loc v)) = 0)
    (tests : Tests A o p) : Flag.Ordinary G := by
  refine ⟨restriction_injective o G tests.two,?_⟩
  obtain ⟨W,_,_,F,lower,detect⟩ := tests.one
  have : ∀ v, Finite (HAt A ν (fun _ => 𝓝) v) := fun v => (site_finite G ℓ b v).1
  have : ∀ v, FiniteDimensional k (HAt A ν (fun _ => 𝓝) v) := fun _ => by infer_instance
  have : FiniteDimensional k (LocalH1 A ν (fun _ => 𝓝)) := finite_of_places A _ _
  let w := fun x => χ (o.t x)
  have nz (x : X) : w x ≠ 0 := ((Group.isUnit _).map χ).ne_zero
  have move (g : Γ) (x : X) : χ g * w (g⁻¹ • x) = w x := by
    unfold w
    rw [← map_mul,← o.move,map_mul,scalar_fix,mul_one]
  rw [rank A X p G ℓ b agree (Weights.perfect w nz) (Weights.scale w nz move) deg zero]
  exact lower.trans (Nat.mul_le_mul_left _ (located_rank o G F detect))

end ECPoints.Global.PermutationTest

namespace ECPoints.Global.SylowPower
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
open Function Module Representation PermutationTest
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes} {Γ Q V S : Type} [Group Γ] [Group Q] [Finite Q]
  [AddCommGroup V] [Module (ZMod p) V] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {A : Sites Γ S} [Fintype S] [∀ v, TopologicalSpace (A.D v)]
  [∀ v, IsTopologicalGroup (A.D v)]
  {μ : Representation (ZMod p) Γ V} {χ : Γ →* ZMod p}
  (φ : Γ →* Q) (P : Sylow p Q) [Fintype (Q ⧸ (P : Subgroup Q))]
  (G : Diagram A μ (𝓝) (fun _ => 𝓝)) (lc : IsLocallyConstant φ)
  (ℓ : S → Nat.Primes) (b : ∀ v, Local.FieldBase p (ℓ v) (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
local notation "X" => Q ⧸ (P : Subgroup Q)

include agree in
theorem ordinary (sur : Surjective φ) (hχ : φ.ker ≤ χ.ker)
    (deg : ∑ v, (b v).deg = 1)
    (tests : let := MulAction.compHom X φ
             Tests A (orbit φ P lc sur) p) : Flag.Ordinary (small φ P G lc) := by
  let := MulAction.compHom X φ
  let G₀ : Diagram A (scalar p Γ) (𝓝) (fun _ => 𝓝) :=
    { mul := G.mul
      local_mul := G.local_mul
      loc := G.loc
      act := fun _ => Filter.Eventually.of_forall fun _ => rfl
      pos := fun _ => Positive.silent _ _ }
  exact PermutationTest.ordinary A (orbit φ P lc sur) (small φ P G lc) ℓ b agree
    (scalar_fixed φ P hχ) deg (local_zero φ P G₀ lc ℓ b agree (fun _ _ => rfl) hχ) tests

end ECPoints.Global.SylowPower

#print axioms ECPoints.Global.SylowPower.ordinary
