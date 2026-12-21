import Bridge.SchemeTate
import OAI.NumberTheory.Transcendence.Modularity.EC.WeilProof

/-!
# Identifying the determinant form with the geometric Weil pairing

The chosen compatible grid of the p-adic Tate module fixes a primitive
root of unity at each finite level. With these roots the determinant
form on the archived interface recovers the geometric pairing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
namespace ECPoints.Canonical
open OAI.NumberTheory.Transcendence Modularity
open OAI.NumberTheory.RankCircuits.XL North Reef
open Curve Tate
open Selmer.SwitchRing.Frame.Arithmetic TateData

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)

abbrev curve := (model E).map (Rat.castHom QB)
abbrev Tor := (curve E).torsion (p.val^n)

def toProj : Geom E ≃+ (curve E).Pt := (affine (curve E)).symm

def lift : Lane p →+ Tor E p n :=
  ((toProj E).toAddMonoidHom.comp ((grid E p).node n)).codRestrict _ (by
    intro v
    change p.val^n • toProj E ((grid E p).node n v) = 0
    rw [← map_nsmul, (grid E p).kill n v, map_zero])

theorem lift_eq (v w : Lane p) :
    lift E p n v = lift E p n w ↔ mask p n v = mask p n w := by
  rw [Subtype.ext_iff]
  change toProj E ((grid E p).node n v) = toProj E ((grid E p).node n w) ↔ _
  rw [(toProj E).injective.eq_iff, (grid E p).node_eq]

theorem lift_onto : Function.Surjective (lift E p n) := by
  intro P
  have hp : p.val^n • (toProj E).symm P.val = 0 := by
    rw [← map_nsmul, show p.val^n • P.val = 0 from P.property,map_zero]
  obtain ⟨v,hv⟩ := (grid E p).full n _ hp
  refine ⟨v,Subtype.ext ?_⟩
  change toProj E ((grid E p).node n v) = P.val
  rw [hv,AddEquiv.apply_symm_apply]

def fromVec : Vec (ZMod (p.val^n)) →+ Tor E p n :=
  (mask p n).liftOfSurjective (mask_surjective p n) ⟨lift E p n, fun v hv => by
    change lift E p n v = 0
    rw [← map_zero (lift E p n),lift_eq,map_zero]
    exact hv⟩

theorem fromVec_mask (v : Lane p) : fromVec E p n (mask p n v) = lift E p n v := by
  simp [fromVec]

theorem fromVec_bijective : Function.Bijective (fromVec E p n) := by
  constructor
  · intro x y
    obtain ⟨v,rfl⟩ := mask_surjective p n x
    obtain ⟨w,rfl⟩ := mask_surjective p n y
    rw [fromVec_mask,fromVec_mask]
    exact (lift_eq E p n v w).mp
  · intro P
    obtain ⟨v,rfl⟩ := lift_onto E p n P
    exact ⟨_,fromVec_mask E p n v⟩

def frame : Vec (ZMod (p.val^n)) ≃ₗ[ZMod (p.val^n)] Tor E p n :=
  LinearEquiv.ofBijective ((fromVec E p n).toZModLinearMap _) (fromVec_bijective E p n)

def basis := Module.Basis.ofEquivFun (frame E p n).symm

theorem basis_sum (v : Lane p) :
    mask p n v 0 • basis E p n 0 + mask p n v 1 • basis E p n 1 = lift E p n v := by
  have h := (basis E p n).equivFun_symm_apply (mask p n v)
  rw [Fin.sum_univ_two] at h
  rw [← h]
  unfold basis
  rw [Module.Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  exact fromVec_mask E p n v

theorem law : EC.WeilLaw (curve E) (p.val^n) :=
  let _ : EC.WeilTheory := EC.WeilTheory.assemblyStep
  EC.WeilTheory.law _ (by exact_mod_cast pow_ne_zero n p.property.ne_zero)

def root : QBˣ := EC.wei (basis E p n 0) (basis E p n 1)

theorem primitive : IsPrimitiveRoot (root E p n) (p.val^n) :=
  (law E p n).primitive (basis E p n)

def coefficient : C p n →+* ZMod (p.val^n) :=
  Ideal.Quotient.lift _ (Auto.residue p n) (fun x hx =>
    (Auto.residue_eq_zero_iff p n x).mpr (Ideal.mem_span_singleton.mp hx))

theorem reduce_coeff (a : ℤ_[p]) :
    coefficient p n (reduce p n a) = Auto.residue p n a := rfl

theorem on_grid (v w : Lane p) :
    EC.wei (lift E p n v) (lift E p n w) =
    root E p n ^ (Auto.residue p n (Jet.area v w)).val := by
  let _ : NeZero (p.val^n) := ⟨pow_ne_zero n p.property.ne_zero⟩
  rw [← basis_sum E p n v,← basis_sum E p n w,(law E p n).det_pow]
  simp only [root,Jet.area,map_sub,map_mul]
  rw [mul_comm (mask p n w 0)]
  rfl

theorem canonical (P Q : Level E p n) :
    (curve E).weil (p.val^n) (toProj E P.val) (toProj E Q.val) =
      root E p n ^ (coefficient p n (pair E p n P Q)).val := by
  obtain ⟨v,rfl⟩ := onto E p n P
  obtain ⟨w,rfl⟩ := onto E p n Q
  rw [pair_node, reduce_coeff]
  exact on_grid E p n v w

def axis (p : Nat.Primes) (i : Fin 2) : Lane p := Pi.single i 1

theorem basis_node (i : Fin 2) : basis E p n i = lift E p n (axis p i) := by
  rw [← basis_sum E p n (axis p i)]
  have h (j : Fin 2) : mask p n (axis p i) j =
      if j = i then (1 : ZMod (p.val^n)) else 0 := by
    change Auto.residue p n (axis p i j) = _
    by_cases hj : j = i
    · simp [axis,hj]
    · simp [axis,hj]
  rw [h,h]
  fin_cases i <;> simp

private theorem lower {m k u : ℕ} (hu : u = m * k) (h : u ≠ 0)
    (P Q : (curve E).torsion u) :
    (curve E).weil k (m • P.val) (m • Q.val) = EC.wei P Q ^ m := by
  subst u
  let _ : EC.LevelWeilTheory := EC.LevelWeilTheory.assemblyStep
  exact EC.LevelWeilTheory.lower _ m k h P Q

theorem next (v : Lane p) :
    p.val • (lift E p (n+1) v).val = (lift E p n v).val := by
  change p.val • toProj E ((grid E p).node (n+1) v) = toProj E ((grid E p).node n v)
  rw [← map_nsmul,← (grid E p).compat n v]

theorem compatible : root E p (n+1) ^ p.val = root E p n := by
  have hu := lower E (pow_succ' p.val n) (pow_ne_zero (n+1) p.property.ne_zero)
    (lift E p (n+1) (axis p 0)) (lift E p (n+1) (axis p 1))
  rw [next,next] at hu
  unfold root
  rw [basis_node,basis_node,basis_node,basis_node]
  exact hu.symm

theorem primitive_tower (a : ℕ) : root E p (n+a) ^ (p.val^a) = root E p n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc,pow_succ',pow_mul,compatible,ih]

theorem root_action (g : GQ) :
    g (root E p n : QB) =
      (root E p n : QB) ^ (Auto.residue p n (character p g)).val := by
  apply cycl_pow p g
  change (Units.coeHom QB (root E p n)) ^ (p.val^n) = 1
  rw [← map_pow,(primitive E p n).pow_eq_one,map_one]

theorem coeff_bijective : Function.Bijective (coefficient p n) := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact fun h => (proj_eq p.val ℤ_[p] n a b).mpr
      ((Auto.residue_eq_iff p n a b).mp h)
  · intro x
    exact ⟨(x.val : C p n), (map_natCast (coefficient p n) x.val).trans
      (ZMod.natCast_zmod_val x)⟩

theorem normalization (P Q : Level E p n) :
    (curve E).IsWeil (p.val^n) (toProj E P.val) (toProj E Q.val)
      (root E p n ^ (coefficient p n ((levels E p).pair n P Q)).val) := by
  change (curve E).IsWeil (p.val^n) (toProj E P.val) (toProj E Q.val)
    (root E p n ^ (coefficient p n (pair E p n P Q)).val)
  rw [← canonical E p n P Q]
  obtain ⟨v,rfl⟩ := onto E p n P
  obtain ⟨w,rfl⟩ := onto E p n Q
  exact (law E p n).isWeil (lift E p n v) (lift E p n w)

theorem scheme_normalization (P Q : (schemeData E p).torsion n) :
    (curve E).IsWeil (p.val^n)
      (toProj E (compare E P.val)) (toProj E (compare E Q.val))
      (root E p n ^ (coefficient p n ((schemeLevels E p).pair n P Q)).val) :=
  normalization E p n (compareLevel E p n P) (compareLevel E p n Q)

theorem change_level (a : ℕ) (P Q : Level E p (n+a)) :
    (curve E).weil (p.val^n) (p.val^a • toProj E P.val) (p.val^a • toProj E Q.val) =
      (curve E).weil (p.val^(n+a)) (toProj E P.val) (toProj E Q.val) ^ (p.val^a) := by
  obtain ⟨v,rfl⟩ := onto E p (n+a) P
  obtain ⟨w,rfl⟩ := onto E p (n+a) Q
  exact lower E ((pow_add p.val n a).trans (mul_comm _ _))
    (pow_ne_zero _ p.property.ne_zero) (lift E p (n+a) v) (lift E p (n+a) w)

end ECPoints.Canonical

#print axioms ECPoints.Canonical.fromVec_bijective
#print axioms ECPoints.Canonical.primitive
#print axioms ECPoints.Canonical.canonical
#print axioms ECPoints.Canonical.compatible
#print axioms ECPoints.Canonical.primitive_tower
#print axioms ECPoints.Canonical.root_action
#print axioms ECPoints.Canonical.coeff_bijective
#print axioms ECPoints.Canonical.normalization
#print axioms ECPoints.Canonical.scheme_normalization
#print axioms ECPoints.Canonical.change_level
