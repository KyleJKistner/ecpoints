import Bridge.ProcyclicPrimary

/-!
# The archived divisible group is the full geometric primary group

The map forgets the condition of being fixed by discarded inertia.
No auxiliary basis is chosen for this comparison. The uniformizer
acts by rotation minus one on the image, at every precision.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 250000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open KummerPreimage.Tower

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "D" => data E p hp good C complete χ lc
local notation "u" => frame E p hp good C complete χ lc
local notation "A₀" => matrix E p hp good C complete χ
local notation "ρ₀" => act E p hp good C complete χ lc
local notation "X₀" => Tuples p.val (P)
local notation "T₀" => absolutePrimary E p

noncomputable abbrev signedTower :
    Tower C.π (integral (A₀)) (𝓝) (twist E p hp good C complete χ) :=
  letI := tupleModule C (D₀).prime (P)
  (D).frameAt (u) (A₀) (ρ₀)

local notation "W₀" => signedTower E p hp good C complete χ lc

theorem signedCompatible : (W₀).Compatible :=
  letI := tupleModule C (D₀).prime (P)
  (D).frameAt_compatible (u) (A₀) (ρ₀)

local notation "c₀" => signedCompatible E p hp good C complete χ lc

noncomputable abbrev signedGroup : AddSubgroup (X₀) := primaryGroup (c₀)
local notation "V₀" => signedGroup E p hp good C complete χ lc


theorem signed_phi : (W₀).φ = TupleLevel.pi p.val (P) := by
  let := tupleModule C (D₀).prime (P)
  exact AddMonoidHom.ext fun x => (TupleLevel.pi_scalar C (D₀).prime x).symm

theorem signed_mem (x : X₀) :
    x ∈ (V₀) ↔ tupleInclusion E p s x ∈ (T₀) := by
  rw [inclusion_primary E p s,← signed_phi E p hp good C complete χ lc]
  constructor
  · rintro ⟨m,v,rfl⟩
    exact ⟨m,(W₀).killed m v⟩
  · rintro ⟨m,h⟩
    exact ⟨m,(W₀).onto_torsion m x h⟩

noncomputable def primaryEquiv : (V₀) ≃+ (T₀) :=
  let f := ((tupleInclusion E p s).comp (V₀).subtype).codRestrict (T₀)
    (fun x => (signed_mem E p hp good C complete χ lc x.val).mp x.property)
  AddEquiv.ofBijective f (by
    constructor
    · exact fun _ _ h => Subtype.ext (tuple_injective E p s (congrArg Subtype.val h))
    · intro z
      obtain ⟨x,h⟩ := primary_lift E p hp good z
      have hx : x ∈ (V₀) := (signed_mem E p hp good C complete χ lc x).mpr
        (h.symm ▸ z.property)
      exact ⟨⟨x,hx⟩,Subtype.ext h⟩)

local notation "b₀" => primaryEquiv E p hp good C complete χ lc

theorem primary_val (x : V₀) :
    ((b₀) x).val = tupleInclusion E p s x.val := rfl

theorem primary_apply (x : V₀) (i : Fin p.val) :
    ((b₀) x).val.val i = (x.val.val i).val := rfl

theorem primary_pi (x : V₀) (n : ℕ) :
    ((b₀) (C.π ^ n • x)).val =
      (TupleLevel.pi p.val (Tate.Geom E) ^ n) ((b₀) x).val := by
  rw [primary_val,primary_val,scalar_pow (c₀),signed_phi,inclusion_pi]

theorem primary_rotate (x : V₀) :
    ((b₀) (C.u • x)).val = rotate p.val (Tate.Geom E) ((b₀) x).val := by
  have h := primary_pi E p hp good C complete χ lc x 1
  rw [pow_one,pow_one] at h
  change ((b₀) ((C.u - 1) • x)).val = rotate p.val (Tate.Geom E) ((b₀) x).val -
      ((b₀) x).val at h
  rw [sub_smul,one_smul,map_sub,AddSubgroup.coe_sub] at h
  exact sub_left_inj.mp h

noncomputable abbrev absoluteLocal (E : WeierstrassCurve ℚ) (p q : Nat.Primes) :
    absoluteTuples E p →+ Tuples p.val (Curve.localGeom E q) :=
  Twist.map (Pt.act (A := E) (North.via q))

theorem primary_local (q : Nat.Primes) (x : V₀) :
    absoluteLocal E p q ((b₀) x).val = localMap E p q s x.val := rfl

include hp good C complete χ lc in
theorem full_pi_division (n : ℕ) (x : T₀) :
    ∃ y : T₀, (TupleLevel.pi p.val (Tate.Geom E) ^ n) y.val = x.val := by
  obtain ⟨w,hw⟩ := primary_divide (c₀) n ((b₀).symm x)
  exact ⟨(b₀) w,by
    rw [← primary_pi E p hp good C complete χ lc,hw,AddEquiv.apply_symm_apply]⟩

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.primaryEquiv
#print axioms ECPoints.Global.NorthBridge.Signed.primary_pi
#print axioms ECPoints.Global.NorthBridge.Signed.primary_rotate
#print axioms ECPoints.Global.NorthBridge.Signed.primary_local
#print axioms ECPoints.Global.NorthBridge.Signed.full_pi_division
