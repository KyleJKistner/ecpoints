import Bridge.ThetaTransport
import Bridge.KummerHalf
import OAI.NumberTheory.Transcendence.Modularity.EC.WeilProof

/-!
# The Weil pairing in any residual frame at q

Use the actual projective torsion above ℚ_q. The Weil commutator
in the specified frame is a nonzero scalar times the determinant
in the local Tate line. No choice of local invariant map is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500

namespace ECPoints.Curve
open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Module Selmer Function
open scoped Topology ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p
local notation "V" => Leaf p
local notation "j" => Rat.castHom (QL q)

abbrev localModel := Theta.base E j
abbrev localTorsion := (localModel E q).torsion p.val

theorem local_weil_law : EC.WeilLaw (localModel E q) p.val :=
  let _ : EC.WeilTheory := EC.WeilTheory.assemblyStep
  EC.WeilTheory.law _ (by exact_mod_cast p.property.ne_zero)

def toLocalTorsion : V →+ localTorsion E p q :=
  ((Theta.project E j).toAddMonoidHom.comp (localEmbed E p q)).codRestrict _ fun v =>
    (Theta.torsion E p.val j (localEmbed E p q v) (embed_killed E p q v)).property

theorem toLocalTorsion_bijective : Bijective (toLocalTorsion E p q) := by
  let f := Theta.project E j
  constructor
  · intro x y h
    exact embed_injective E p q (f.injective (congrArg Subtype.val h))
  · intro P
    have e : p.val • f.symm P.val = 0 := by
      rw [← map_nsmul,show p.val • P.val = 0 from P.property,map_zero]
    obtain ⟨v,hv⟩ := embed_full E p q (f.symm P.val) e
    refine ⟨v,Subtype.ext ?_⟩
    change f (localEmbed E p q v) = P.val
    rw [hv,f.apply_symm_apply]

def localTorEquiv : V ≃ₗ[k] localTorsion E p q :=
  LinearEquiv.ofBijective ((toLocalTorsion E p q).toZModLinearMap _)
    (toLocalTorsion_bijective E p q)

variable (b : Coordinates p)

def localWeilBasis : Basis (Fin 2) k (localTorsion E p q) :=
  (Basis.finTwoProd k).map (b.symm.trans (localTorEquiv E p q))

theorem local_expansion (v : V) :
    (b v).1 • localWeilBasis E p q b 0 + (b v).2 • localWeilBasis E p q b 1 =
    toLocalTorsion E p q v := by
  let f := b.symm.trans (localTorEquiv E p q)
  change (b v).1 • f (Basis.finTwoProd k 0) + (b v).2 • f (Basis.finTwoProd k 1) = _
  rw [← map_smul f,← map_smul f,← map_add f,Basis.finTwoProd_zero,Basis.finTwoProd_one]
  have h : (b v).1 • ((1,0) : k × k) + (b v).2 • ((0,1) : k × k) = b v := by
    ext <;> simp
  rw [h]
  exact congrArg (localTorEquiv E p q) (b.symm_apply_apply v)

def localRoot := EC.wei (localWeilBasis E p q b 0) (localWeilBasis E p q b 1)

theorem local_weil_pow (x y : V) :
    EC.wei (toLocalTorsion E p q x) (toLocalTorsion E p q y) =
    localRoot E p q b ^ ((volume p b).pair x y).val := by
  rw [← local_expansion E p q b x,← local_expansion E p q b y,(local_weil_law E p q).det_pow]
  change localRoot E p q b ^ ((b x).1 * (b y).2 - (b y).1 * (b x).2).val = _
  rw [mul_comm (b y).1]
  rfl

theorem local_weil_coord :
    ∃ u : k, u ≠ 0 ∧ ∀ x y : V,
      EC.wei (toLocalTorsion E p q x) (toLocalTorsion E p q y) =
        Base.root q p (u * (volume p b).pair x y) := by
  have h : IsPrimitiveRoot (localRoot E p q b) p.val :=
    (local_weil_law E p q).primitive (localWeilBasis E p q b)
  obtain ⟨a,ha⟩ := Base.exists_root q p h.pow_eq_one
  refine ⟨a,?_,?_⟩
  · intro e
    rw [e,AddChar.map_zero_eq_one] at ha
    exact h.ne_one p.property.one_lt ha.symm
  · intro x y
    rw [local_weil_pow E p q b,← ha]
    erw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,
      ZMod.natCast_zmod_val,mul_comm]
    rfl

end ECPoints.Curve
#print axioms ECPoints.Curve.localTorEquiv
#print axioms ECPoints.Curve.local_weil_coord
