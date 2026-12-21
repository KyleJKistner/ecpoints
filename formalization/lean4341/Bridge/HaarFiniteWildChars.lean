import Bridge.EulerHere
import Bridge.UnramifiedFrobenius

/-!
# Two generators detected by continuous additive characters at p

For odd p the tame twist is nontrivial. Local duality and the Euler
characteristic formula give dimension two for continuous additive
characters of the local Galois group. An arithmetic Frobenius and a
single inertia element detected by a mod-p character therefore
determine every such character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400

namespace ECPoints.Conductor.HaarFinite.Wild
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def Modularity.Def.LocalEP
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Local Module Function
open scoped Topology Classical

variable (p : Nat.Primes)
local notation "k" => ZMod p
local notation "Γ" => GLoc p
local notation "L" => trivR (k) (Γ)


theorem twist_ne (hp : 3 ≤ p.val) : (Curve.localBase p).T ≠ (L) := by
  intro h
  have he := congrArg (fun ρ : Representation (k) (Γ) (k) => ρ (tau p) 1) h
  change ((Curve.localBase p).w (tau p)).val * 1 = 1 at he
  rw [mul_one,← Curve.at_p] at he
  have hu : cycl₁ p (loc p (tau p)) = 1 := Units.ext he
  have hc : orderOf (cycl₁ p (loc p (tau p))) = p.val - 1 :=
    (IsPrimitiveRoot.coe_units_iff.mp (primitive_cycl₁_tau p)).eq_orderOf.symm
  rw [hu,orderOf_one] at hc
  omega

theorem dim_chars (hp : 3 ≤ p.val) : finrank (k) (Z (L)) = 2 := by
  have e := D_triv (Curve.localBase p) SESUpgrade.assemblyStep
  have hdeg : (Curve.localBase p).deg = 1 := Classes.degree p
  rw [D,hdeg,top_dim (Curve.localBase p) SESUpgrade.assemblyStep lc_triv,
    hom_line_zero (Ne.symm (twist_ne p hp)), Module.finrank_self] at e
  omega

def toZ (f : (Γ) →* Multiplicative (k)) (lc : IsLocallyConstant f) : Z (L) :=
  ⟨fun g => (f g).toAdd, lc.comp Multiplicative.toAdd, by
    intro g h
    change (f (g * h)).toAdd = (f h).toAdd + (f g).toAdd
    rw [map_mul, add_comm]
    rfl⟩

def degreeChar : (Γ) →* Multiplicative (k) :=
  (ZHat.mod p.val).toAddMonoidHom.toMultiplicative.comp (Curve.northDegree p).d

theorem degreeChar_lc : IsLocallyConstant (degreeChar p) := by
  have hc := (ZHat.continuous_mod p.val).comp
    (continuous_toAdd.comp (Curve.northDegree p).cont)
  exact ((IsLocallyConstant.iff_continuous _).mpr hc).comp Multiplicative.ofAdd

def evaluate (t : Γ) : Z (L) →ₗ[k] ((k) × (k)) where
  toFun z := (z.val (frob p), z.val t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_injective (hp : 3 ≤ p.val) {t : Γ} (hi : t ∈ inertia p)
    (c : (Γ) →* Multiplicative (k)) (lc : IsLocallyConstant c)
    (ht : c t = Multiplicative.ofAdd 1) : Injective (evaluate p t) := by
  have : Finite (Z (L)) := finiteZ (Curve.localBase p) lc_triv
  have hd : finrank (k) (Z (L)) = finrank (k) ((k) × (k)) := by
    rw [dim_chars p hp,finrank_prod,Module.finrank_self]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
  let z := toZ p (degreeChar p) (degreeChar_lc p)
  let y := toZ p c lc
  have ez : evaluate p t z = (1,0) := by
    change (ZHat.mod p.val (((Curve.northDegree p).d (frob p)).toAdd),
      ZHat.mod p.val (((Curve.northDegree p).d t).toAdd)) = (1,0)
    rw [(Curve.northDegree p).frob,(Curve.northDegree p).trivial.mpr hi]
    simp
  have ey : evaluate p t y = ((c (frob p)).toAdd,1) := by
    change ((c (frob p)).toAdd, (c t).toAdd) = _
    rw [ht]
    rfl
  rintro ⟨a,b⟩
  refine ⟨(a - b * (c (frob p)).toAdd) • z + b • y, ?_⟩
  rw [map_add, map_smul, map_smul, ez, ey]
  ext <;> simp [smul_eq_mul]

theorem char_one (hp : 3 ≤ p.val) {t : Γ} (hi : t ∈ inertia p)
    (c : (Γ) →* Multiplicative (k)) (lc : IsLocallyConstant c)
    (ht : c t = Multiplicative.ofAdd 1)
    (f : (Γ) →* Multiplicative (k)) (hf : IsLocallyConstant f)
    (hF : f (frob p) = 1) (hI : f t = 1) (g : Γ) : f g = 1 := by
  have h : toZ p f hf = 0 := by
    apply eval_injective p hp hi c lc ht
    rw [map_zero]
    change ((f (frob p)).toAdd,(f t).toAdd) = (0,0)
    rw [hF,hI]
    rfl
  apply Multiplicative.toAdd.injective
  exact congrArg (fun z : Z (L) => z.val g) h

end ECPoints.Conductor.HaarFinite.Wild
#print axioms ECPoints.Conductor.HaarFinite.Wild.dim_chars
#print axioms ECPoints.Conductor.HaarFinite.Wild.char_one
