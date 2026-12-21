import Bridge.ProcyclicColumnPair

/-!
# Commuting square for signed columns at every precision

The localized signed Tate frame modulo the cyclotomic uniformizer
gives the finite two-column frame built from the ordinary local torsion
at the same index. The proof uses only the geometric order on points.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 180000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.PadicChart TupleLevel
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (q : Nat.Primes) (m : ℕ)

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "D" => data E p hp good C complete χ lc
local notation "u" => frame E p hp good C complete χ lc
local notation "B₀" => Curve.localGeom E q
local notation "x₀" => localColumn E p hp good q m
local notation "U" => tupleModel C (TateData.prime D₀) (P)
local notation "U₁" => tupleModel C (TateData.prime D₀) (B₀)
local notation "f₀" => localPoint E q s
local notation "f₁" => localMap E p q s

theorem embed_map (z : P) :
    letI := tupleModule C (D₀).prime (P)
    letI := tupleModule C (D₀).prime (B₀)
    (f₁) ((U).embed z) = (U₁).embed ((f₀) z) := by
  let := tupleModule C (D₀).prime (P)
  let := tupleModule C (D₀).prime (B₀)
  apply Subtype.ext
  funext i
  change (f₀) ((U).coord ((U).embed z) i) = (U₁).coord ((U₁).embed ((f₀) z)) i
  rw [(U).coord_embed,(U₁).coord_embed]
  simp only [Augment.diff,Augment.spike,map_sub]
  split_ifs <;> simp

theorem single_map (i : Two) :
    letI := tupleModule C (D₀).prime (P)
    (f₁) ((D).tower.t m ((u) (Pi.single i 1))) = (column ((x₀) i)).val := by
  let := tupleModule C (D₀).prime (P)
  let := tupleModule C (D₀).prime (B₀)
  have ho : Surjective (TupleLevel.pi p.val (B₀)) := Twist.onto E p q C (D₀).prime
  rw [columns E p hp good C complete χ lc,column_archive C (D₀).prime ho]
  let z := (D₀).tower.t m ((D₀).basis (Pi.single i 1))
  change Twist.linearMap C (D₀).prime (f₀) (Augment.factor C ^ m • (U).embed z) =
    Augment.factor C ^ m • (U₁).embed ((f₀) z)
  rw [map_smul]
  exact congrArg (fun x => Augment.factor C ^ m • x) (embed_map E p hp good C q z)

theorem scaled_map (i : Two) (r : J) :
    letI := tupleModule C (D₀).prime (P)
    (f₁) ((D).tower.t m ((u) (r • Pi.single i 1))) =
      (Coeff.action C m (B₀) (C.fJ m r) (column ((x₀) i))).val := by
  let := tupleModule C (D₀).prime (P)
  let := tupleModule C (D₀).prime (B₀)
  let a := (D).O.approx m r
  have ha : C.fJ m r = Coeff.projection C m a :=
    (C.eq m _ _).mpr ((D).O.approx_spec m r)
  rw [map_smul, ha,Coeff.apply_repr]
  let z := (D).tower.t m ((u) (Pi.single i 1))
  change Twist.linearMap C (D₀).prime (f₀) (a • z) = _
  rw [map_smul]
  exact congrArg (fun x => a • x) (single_map E p hp good C complete χ lc q m i)

theorem frame_map (x : Two → J) :
    letI := tupleModule C (D₀).prime (P)
    (f₁) ((D).tower.t m ((u) x)) =
      (Twist.Higher.frameMap E p q m C ((x₀) 0) ((x₀) 1) (C.fJ m ∘ x)).val := by
  let := tupleModule C (D₀).prime (P)
  have hx := (Pi.basisFun J Two).sum_repr x
  simp only [Pi.basisFun_repr,Pi.basisFun_apply,Fin.sum_univ_two] at hx
  conv_lhs => rw [← hx]
  rw [map_add,map_add,map_add,scaled_map E p hp good C complete χ lc q m,
    scaled_map E p hp good C complete χ lc q m]
  rfl

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.single_map
#print axioms ECPoints.Global.NorthBridge.Signed.scaled_map
#print axioms ECPoints.Global.NorthBridge.Signed.frame_map
