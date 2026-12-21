import Bridge.ProcyclicWeil
import Bridge.Norm

/-!
# Signed integral columns on the restricted Galois group

A single integral frame is chosen before the support diagrams, the switch
characters and the precision. Its entries at level one are the specified
residual coordinates. Its determinant reduces to the same cyclotomic
character used for the mixed trace.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 150000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π)
  (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "R" => GKS (supQ s)
local notation "U" => tupleModel C (TateData.prime D₀) (P)
local notation "f" => TateData.coefficient D₀ C complete

noncomputable abbrev twist : (R) →* AddMonoid.End (Tuples p.val (P)) :=
  letI := tupleModule C (D₀).prime (P)
  pointTwist ((U).plain (D₀) complete) χ

noncomputable abbrev data :
    letI := tupleModule C (D₀).prime (P)
    C.Geometric (twist E p hp good C complete χ) (𝓝) Two :=
  letI := tupleModule C (D₀).prime (P)
  pointData ((U).plain (D₀) complete) χ lc

noncomputable abbrev matrix : (R) →* Matrix Two Two J :=
  baseline C χ (baseMatrices (D₀).action (D₀).basis (f))

noncomputable abbrev multiplier : (R) →* J :=
  (f).toMonoidHom.comp (tateCharacter p hp)


local notation "D" => data E p hp good C complete χ lc
local notation "A" => matrix E p hp good C complete χ
local notation "d" => multiplier E p hp good C complete

theorem det {m r : ℕ} (bound : m ≤ (p.val-1)*r) (g : R) :
    coeff C (D₀).prime bound (Prime.powerCharacter hp r g) = C.fJ m ((d) g) :=
  tate_det E p hp good C (f) bound g

theorem small : smallChar C (d) = Prime.character hp :=
  tate_small p hp C (f)

theorem exists_frame :
    letI := tupleModule C (D₀).prime (P)
    ∃ u : (Two → J) ≃ₗ[J] (D).T, (D).frameMatrix u = (A) ∧
      HasDet (A) (d) ∧
      (∀ i, u (Pi.single i 1) = (U).columns (D₀) complete i) ∧
      (∀ x, (D).tower.t 1 (u x) = ((D).first (C.ρ ∘ x)).val) ∧
      ∀ g x, u ((A) g *ᵥ x) = (D).action g (u x) := by
  let := tupleModule C (D₀).prime (P)
  let W := tateLevels E p hp good
  obtain ⟨u,eq,hdet,hcol,hfirst,hact,_⟩ := of_columns (ι := Unit)
    (D₀).basis (D₀).action (f) (D) ((U).columns (D₀) complete) χ
    W.integral W.alternating W.nonzero (tateCharacter p hp)
    W.equivariant ((D₀).star_fixed C (f))
    ((U).first_columns (D₀) complete) ((U).signed_columns (D₀) complete (f) χ lc)
  exact ⟨u,eq,hdet,hcol,hfirst,hact⟩


noncomputable def frame :
    letI := tupleModule C (D₀).prime (P)
    (Two → J) ≃ₗ[J] (D).T :=
  (exists_frame E p hp good C complete χ lc).choose

local notation "u" => frame E p hp good C complete χ lc

theorem frame_matrix :
    letI := tupleModule C (D₀).prime (P)
    (D).frameMatrix (u) = (A) :=
  (exists_frame E p hp good C complete χ lc).choose_spec.1

include lc in
theorem hasDet : HasDet (A) (d) :=
  (exists_frame E p hp good C complete χ lc).choose_spec.2.1

theorem columns (i : Two) :
    letI := tupleModule C (D₀).prime (P)
    (u) (Pi.single i 1) = (U).columns (D₀) complete i :=
  (exists_frame E p hp good C complete χ lc).choose_spec.2.2.1 i

theorem first (x : Two → J) :
    letI := tupleModule C (D₀).prime (P)
    (D).tower.t 1 ((u) x) = ((D).first (C.ρ ∘ x)).val :=
  (exists_frame E p hp good C complete χ lc).choose_spec.2.2.2.1 x

theorem act (g : R) (x : Two → J) :
    letI := tupleModule C (D₀).prime (P)
    (u) ((A) g *ᵥ x) = (D).action g ((u) x) :=
  (exists_frame E p hp good C complete χ lc).choose_spec.2.2.2.2 g x

theorem first_value (x : Two → J) (i : Fin p.val) :
    letI := tupleModule C (D₀).prime (P)
    ((D).tower.t 1 ((u) x)).val i = ((D₀).first (C.ρ ∘ x)).val := by
  let := tupleModule C (D₀).prime (P)
  rw [first E p hp good C complete χ lc]
  exact (U).geometric_first ((U).action (geomAction E s)) (geomAction E s) (D₀).prime
    (D₀).size complete (D₀).divisible (D₀).orbit ((U).action_apply _) (D₀).first (C.ρ ∘ x) i


theorem twist_apply (g : R) (x : Tuples p.val (P)) (i : Fin p.val) :
    (twist E p hp good C complete χ g x).val i =
      geomAction E s g (x.val (i - χ (.ofMul g))) := by
  let := tupleModule C (D₀).prime (P)
  exact (U).coordinate (D₀) complete χ g x i

theorem tuple_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → Additive (R) →+ Fin p.val) :
    letI := tupleModule C (D₀).prime (P)
    TupleTransport C (D₀) complete χ ψ lc (U) (A) (u)
      (act E p hp good C complete χ lc) := by
  let := tupleModule C (D₀).prime (P)
  exact Selmer.SwitchRing.Frame.Arithmetic.transport C (D₀) complete χ ψ lc
    (U) (A) (u) (act E p hp good C complete χ lc)

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.det
#print axioms ECPoints.Global.NorthBridge.Signed.exists_frame
#print axioms ECPoints.Global.NorthBridge.Signed.act
#print axioms ECPoints.Global.NorthBridge.Signed.hasDet
#print axioms ECPoints.Global.NorthBridge.Signed.first_value
#print axioms ECPoints.Global.NorthBridge.Signed.tuple_transport
