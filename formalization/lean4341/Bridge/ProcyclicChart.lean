import Bridge.ProcyclicColumns
import Bridge.LocalTupleKummer

/-!
# Twisted local embeddings in the signed quotient frame

Every retained place uses the full local point group, even when the
global geometric point group has been restricted. The first kernel is
the same diagonal copy of the specified residual coordinates at every
place. No reduction or nonramification hypothesis on a retained place
is used here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 150000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.PadicChart
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (q : Nat.Primes)

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "B₀" => Tuples p.val (Curve.localGeom E q)
local notation "T₀" => Tuples p.val (P)
local notation "j" => Prime.loc point s q

noncomputable abbrev localChar : Additive (North.GLoc q) →+ Fin p.val :=
  χ.comp (MonoidHom.toAdditive (j))

local notation "ξ" => localChar p χ q

include lc in
theorem localChar_lc : LC₁ (𝓝) (fun g => (ξ) (.ofMul g)) :=
  fun g => (Prime.continuous_loc point s q).continuousAt.eventually (lc ((j) g))

noncomputable abbrev localPoint (s : Set Nat.Primes) :
    unramifiedPoints E s →+ Curve.localGeom E q :=
  (Pt.act (A := E) (North.via q)).comp (unramifiedPoints E s).subtype


noncomputable abbrev localMap (s : Set Nat.Primes) :
    Tuples p.val (unramifiedPoints E s) →+ (B₀) :=
  Twist.map (localPoint E q s)

omit [E.IsElliptic] in
theorem localMap_injective (s : Set Nat.Primes) : Injective (localMap E p q s) :=
  Twist.map_injective ((Pt.act_injective (A := E) (North.via q)).comp Subtype.val_injective)

omit [E.IsElliptic] in
theorem localPoint_act (g : North.GLoc q) (x : P) :
    localPoint E q s (geomAction E s ((j) g) x) =
      Curve.localAction E q g (localPoint E q s x) := by
  change Pt.act (North.via q) (geomAction E s ((j) g) x).val =
    Pt.act (g : North.QL q →+* North.QL q) (Pt.act (North.via q) x.val)
  rw [geomAction_loc]
  change Pt.act (North.via q) (Pt.act (North.loc q g : North.QB →+* North.QB) x.val) = _
  rw [Pt.act_act,Pt.act_act]
  exact congrArg (fun r => Pt.act r x.val) (RingHom.ext (North.via_loc q g))

theorem localMap_act (g : North.GLoc q) (x : T₀) :
    localMap E p q s (twist E p hp good C complete χ ((j) g) x) =
      Twist.localU E p q (ξ) g (localMap E p q s x) := by
  apply Subtype.ext
  funext i
  change localPoint E q s ((twist E p hp good C complete χ ((j) g) x).val i) = _
  rw [twist_apply,localPoint_act]
  rfl


local notation "D" => data E p hp good C complete χ lc
local notation "F" => frame E p hp good C complete χ lc

/-- The reduction through the signed frame is exactly the local diagonal embedding. -/
theorem map_first (x : Two → J) :
    letI := tupleModule C (D₀).prime (P)
    localMap E p q s ((D).tower.t 1 ((F) x)) =
      (Twist.diag E p q (ξ)).i (C.ρ ∘ x) := by
  let := tupleModule C (D₀).prime (P)
  apply Subtype.ext
  funext i
  change localPoint E q s (((D).tower.t 1 ((F) x)).val i) = _
  rw [first_value E p hp good C complete χ lc]
  rfl

theorem full_first (b : B₀) :
    letI := tupleModule C (D₀).prime (Curve.localGeom E q)
    C.uniformInOrder • b = 0 → ∃ x, localMap E p q s x = b := by
  let := tupleModule C (D₀).prime (Curve.localGeom E q)
  intro hb
  obtain ⟨v,hv⟩ := Twist.full E p q (0 : Additive (North.GLoc q) →+ Fin p.val)
    C (D₀).prime b ((Twist.as_scalar E p q C (D₀).prime b).trans hb)
  let x := ((D₀).first v).val
  have hx : p.val • x = 0 := AddMonoidHom.mem_ker.mp ((D₀).first v).property
  have hs : ∑ _ : Fin p.val, x = 0 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,hx]
  exact ⟨⟨fun _ => x,hs⟩,hv⟩


/-- The global point group is smaller than the absolute group. The local
point group and the finite-index lattice are unchanged. -/
noncomputable def chart :
    letI := tupleModule C (D₀).prime (P)
    LocalChart C (twist E p hp good C complete χ) (j) (𝓝) q.val := by
  letI := tupleModule C (D₀).prime (P)
  letI := tupleModule C (D₀).prime (Curve.localGeom E q)
  have cp := localChar_lc p χ lc q
  let hL := Twist.exists_local E p q (ξ) cp
  let U := tupleModel C (D₀).prime (Curve.localGeom E q)
  refine {
    B := Tuples p.val (Curve.localGeom E q)
    group := inferInstance
    module := tupleModule C (D₀).prime (Curve.localGeom E q)
    U := Twist.localU E p q (ξ)
    commute := ?_
    orbit := Twist.orbit E p q (ξ) cp
    compact := Twist.compact _
    divisible := U.divisible ((Reef.geometry.fibrous (spread E (North.QL q))).divide
      p.property.ne_zero)
    i := Twist.linearMap C (D₀).prime (localPoint E q s)
    inj := localMap_injective E p q s
    equiv := localMap_act E p hp good C complete χ q
    first := full_first E p hp good C q
    Z := ℤ_[q]
    ring := inferInstance
    residue := ZMod q
    field := inferInstance
    finite := inferInstance
    prime := (Nat.irreducible_iff_nat_prime q.val).mpr q.property
    uni := Bridge.uniform _
    ρ := PadicInt.toZMod
    kill := Twist.kill _
    size := Nat.card_zmod _
    L := hL.choose
    index := ?_
    chart := hL.choose_spec.2.some }
  · intro g x
    rw [tuple_root C (D₀).prime,tuple_root C (D₀).prime]
    exact Twist.commute _ _ _ _
  · exact AddSubgroup.finiteIndex_iff_finite_quotient.mp hL.choose_spec.1


local notation "X" => chart E p hp good C complete χ lc q
local notation "a" => matrix E p hp good C complete χ
local notation "h" => act E p hp good C complete χ lc

theorem chart_first (x : Two → J) :
    letI := tupleModule C (D₀).prime (P)
    (X).i ((D).tower.t 1 ((F) x)) =
      (Twist.diag E p q (ξ)).i (C.ρ ∘ x) :=
  map_first E p hp good C complete χ lc q x

theorem chart_phi (b : B₀) :
    letI := tupleModule C (D₀).prime (P)
    ((X).place (D) (F) (a) (h)).φ b = Twist.phi E p q b :=
  (Twist.as_scalar E p q C (D₀).prime b).symm

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.localMap_act
#print axioms ECPoints.Global.NorthBridge.Signed.chart
#print axioms ECPoints.Global.NorthBridge.Signed.chart_first
#print axioms ECPoints.Global.NorthBridge.Signed.chart_phi
