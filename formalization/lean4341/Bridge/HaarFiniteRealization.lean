import Bridge.HaarFiniteCanonical
import Bridge.HaarFiniteIso
import Bridge.ProcyclicPowerSelf

/-!
# Independence of the geometric presentation in the Haar law

The point identification must come from a group scheme comparison.
The cyclotomic root acts on the dual by inverse rotation. This determines
the action of all the completed scalars.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 410000
set_option maxRecDepth 10200

namespace ECPoints.Conductor.HaarFinite
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve CategoryTheory
open ECPoints.Global ECPoints.Global.RelativeVariety
open ECPoints.Global.CyclotomicVariety
open scoped MonObj Fin.CommRing Classical

variable {G : Type} [CommGroup G] [Fintype G]
  (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (hp : 3 ≤ p.val)
  (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
  (φ : MarkedExt G)

local notation "χ₀" => MonoidHom.comp ℓ φ.val
local notation "D" => modelAll E p k (Residues.decode p k (χ₀))
  (Residues.decode_lc p k (χ₀) (RelativeVariety.marked_lc p k ℓ φ))
local notation "K" => Coef.standard p.val k
local notation "T" => SAV.Selmer.QpZp p.val

/-- Geometric realization of the identification with inverse deck action. -/
def Realized (tw : CyclotomicTwistData E p k (χ₀)) : Prop :=
  ∃ c : Realization (D) tw.abVar (twistGeomSubgroup E p k) tw.geomEquiv,
    c.Compatible (K) tw.dualMod

/-- The identity comparison supplies a witness at every character. -/
theorem family_realized : Realized E p k ℓ φ (family E p k hp ℓ φ) := by
  let H := twistGeomSubgroup E p k
  exact ⟨(D).selfRealization H (fun _ => Iff.rfl),
    (D).self_compatible H (fun _ => Iff.rfl) (K) hp⟩

/-- Compatibility gives an isomorphism of the full modules. -/
theorem realized_same (tw : CyclotomicTwistData E p k (χ₀))
    (h : Realized E p k ℓ φ tw) :
    letI := (family E p k hp ℓ φ).dualMod
    letI := tw.dualMod
    SameIsoClass (R := CycloRing p k)
      ((family E p k hp ℓ φ).abVar.SelInf ℚ p.val →+ T)
      (tw.abVar.SelInf ℚ p.val →+ T) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨(c.dualLinear (K) hp tw.dualMod hc).symm⟩

/-- The presentation-independent version, with the action constrained. -/
def RealizedJoint (G : Type) [CommGroup G] [Fintype G] : Prop :=
  ∀ (j : ℕ) (L : G →* Multiplicative (ZMod (p.val ^ (j + 1)))),
    Function.Surjective L →
      ∀ f : ∀ x : MarkedExt G, CyclotomicTwistData E p j (L.comp x.1),
        (∀ x, Realized E p j L x (f x)) → JointAt L f

/-- The universal version over genuine realizations is exactly the law
for the constructed twists. In particular its family binder is inhabited. -/
theorem canonical_iff_realized :
    CanonicalJoint E p hp G ↔ RealizedJoint E p G := by
  constructor
  · intro h j L hL f hf
    exact (h j L hL).congr (fun x => realized_same E p j hp L x (f x) (hf x))
  · intro h j L hL
    exact h j L hL (family E p j hp L) (family_realized E p j hp L)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.family_realized
#print axioms ECPoints.Conductor.HaarFinite.realized_same
#print axioms ECPoints.Conductor.HaarFinite.canonical_iff_realized
