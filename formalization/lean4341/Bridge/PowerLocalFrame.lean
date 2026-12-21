import Bridge.PowerLocalClasses
import Bridge.UnramifiedFrobenius
import Bridge.Ramification

/-!
# The signed integral frame at a good prime

Use exactly the ordinary matrices and the negative baseline of
PrimePowerSwitch.PointPresentation. The ordinary lift need not agree
with the chosen Tate representation integrally. Their reductions agree
by the common geometric torsion coordinates, which suffices modulo p.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace ECPoints.PowerLocal
open Selmer Cyclo KummerPreimage KummerControl SwitchRing Frame
open Selmer.SwitchRing.Frame.Arithmetic
open OAI.NumberTheory.RankCircuits.XL North Gal
open PrimePowerSwitch Additive
open scoped Matrix Topology

section Character
variable {J k : Type} [CommRing J] [StarRing J] [Field k] {N : ℕ} [NeZero N]
  (C : Data J k N) {Γ : Type*} [Group Γ] (χ : Additive Γ →+ Fin N)
  (B : Γ →* Matrix Two Two J)

theorem sign (g : Γ) :
    negative C χ g = star C.u ^ (χ (ofMul g)).val := by
  let t := χ (ofMul g)
  have h : C.u ^ (-t).val * C.u ^ t.val = 1 := by
    rw [← exp_sum C,neg_add_cancel,Fin.val_zero,pow_zero]
  change C.u ^ (-t).val = star C.u ^ t.val
  calc
    _ = C.u ^ (-t).val * (C.u ^ t.val * star C.u ^ t.val) := by
      rw [← mul_pow,C.unitary,one_pow,mul_one]
    _ = _ := by rw [← mul_assoc,h,one_mul]

theorem signed_action (g : Γ) (x : Two → J) :
    integral (baseline C χ B) g x =
      star C.u ^ (χ (ofMul g)).val • (B g *ᵥ x) := by
  change (1 : J) • ((negative C χ g • B g) *ᵥ x) = _
  rw [one_smul,Matrix.smul_mulVec,sign]

omit [NeZero N] in
theorem order_test {s m : ℕ} (h : N = s*m) (hm : 0 < m)
    (prim : IsPrimitiveRoot C.u N) (n : ℕ) :
    (C.u ^ n)^m = 1 ↔ s ∣ n := by
  rw [← pow_mul,prim.pow_eq_one_iff_dvd,h]
  exact ⟨Nat.dvd_of_mul_dvd_mul_right hm,fun hn => Nat.mul_dvd_mul_right hn _⟩

theorem lift_test (m : ℕ) (g u : Γ) (hu : (C.u ^ (χ (ofMul u)).val)^m = 1) :
    (C.u ^ (χ (ofMul (g*u))).val)^m = 1 ↔ (C.u ^ (χ (ofMul g)).val)^m = 1 := by
  change (C.u ^ (χ (ofMul g + ofMul u)).val)^m = 1 ↔ _
  rw [map_add,exp_sum,mul_pow,hu,mul_one]

end Character

section Curve
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (hne : q ≠ p) (good : Ramification.Good E q)
local notation "D" => Tate.data E p

include hne good in
/-- Triviality of good inertia on the full Tate tower, by prime-to-q
injectivity of reduction on each finite layer. -/
theorem inertia_tate (g : GLoc q) (hg : g ∈ inertia q) (x : (D).T) :
    (D).action (loc q g) x = x := by
  obtain ⟨W,hW,hgood⟩ := good
  obtain ⟨r,hi,_,hr⟩ := Reduction.reduce_both hW
  apply sub_eq_zero.mp
  apply (D).tower.separate
  intro m
  apply hi _ (p.val^m) (fun h => hne (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp (q.property.dvd_of_dvd_pow h))))
  · have pow (n : ℕ) (y : Tate.Geom E) : ((D).tower.φ ^ n) y = p.val^n • y := by
      induction n with
      | zero => rw [pow_zero,pow_zero,one_smul]; rfl
      | succ n ih =>
        rw [pow_succ',pow_succ',mul_smul]
        change (D).tower.φ (((D).tower.φ ^ n) y) = _
        rw [(D).phi,ih]
    rw [← pow]
    exact (D).tower.killed _ _
  · rw [map_sub,(D).tower.act,map_sub]
    exact sub_eq_zero.mpr (hr g hg _)

theorem ordinary_bar (g : GQ) :
    PadicInt.toZMod.mapMatrix (matrices (D).action (D).basis g) =
      (Tate.rep E p).bar.rho g := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let x : Two → ℤ_[p] := Pi.single j 1
  have hx : PadicInt.toZMod ∘ x = Pi.single j (1 : ZMod p) := by
    funext i
    by_cases e : i = j <;> simp [x,e]
  have h : PadicInt.toZMod ∘ ((matrices (D).action (D).basis g) *ᵥ x) =
      (Tate.rep E p).bar.rho g *ᵥ Pi.single j 1 := by
    apply (D).first.injective
    apply Subtype.ext
    rw [← (D).first_all]
    change (D).tower.t 1 ((D).basis (actionColumns (D).action (D).basis g *ᵥ x)) = _
    rw [actionColumns_apply,LinearEquiv.apply_symm_apply,(D).tower.act,
      (D).first_all,hx,Tate.residual_action]
  rw [← hx] at h ⊢
  exact (funext (PadicInt.toZMod.map_mulVec (matrices (D).action (D).basis g) x)).symm.trans h

variable {N : ℕ} (M : Coef.Model p.val N)

def ordinary := baseMatrices (D).action (D).basis (coefficient (D) M.C M.complete)

include hne good in
theorem ordinary_inertia (g : GLoc q) (hg : g ∈ inertia q) :
    ordinary E p M (loc q g) = 1 := by
  have h : matrices (D).action (D).basis (loc q g) = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    change actionColumns (D).action (D).basis (loc q g) *ᵥ Pi.single j 1 = _
    rw [actionColumns_apply,inertia_tate E p q hne good g hg,
      LinearEquiv.symm_apply_apply,Matrix.one_mulVec]
  change (coefficient (D) M.C M.complete).mapMatrix
    (matrices (D).action (D).basis (loc q g)) = 1
  rw [h,map_one]

theorem ordinary_congr (g : GQ) (x : Fin 2 → M.A) (k : Fin 2) :
    (p.val : M.A) ∣ (ordinary E p M g *ᵥ x) k - Leading.transport E p M g x k := by
  let f := coefficient (D) M.C M.complete
  let A := matrices (D).action (D).basis g
  let B := (Tate.rep E p).rho g
  have h : PadicInt.toZMod.mapMatrix (A - B) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact ordinary_bar E p g
  have he : f.mapMatrix (A - B) *ᵥ x =
      ordinary E p M g *ᵥ x - Leading.transport E p M g x := by
    rw [map_sub,Matrix.sub_mulVec]
    rfl
  change (p.val : M.A) ∣ (ordinary E p M g *ᵥ x - Leading.transport E p M g x) k
  rw [← he,Matrix.mulVec_apply,dotProduct]
  apply Finset.dvd_sum
  intro l _
  apply dvd_mul_of_dvd_left
  have hd : (p.val : ℤ_[p]) ∣ (A-B) k l :=
    (Bridge.residue p.val _).mp (congrFun (congrFun h k) l)
  have hd' := map_dvd f hd
  rw [map_natCast] at hd'
  exact hd'

end Curve
section Labels
open scoped Fin.CommRing
variable {N s m : ℕ} [NeZero N]
  (q : Nat.Primes) (χ : Additive GQ →+ Fin N)

/-- The image of the actual local inertia group in the marked cyclic factor. -/
def projectedInertia : AddSubgroup (Fin N) :=
  (Subgroup.toAddSubgroup (inertia q)).map
    (χ.comp (MonoidHom.toAdditive (loc q)))

def label (g : GLoc q) : ℕ := (χ (ofMul (loc q g))).val

theorem inertia_labels (h : N = s*m) (hm : 0 < m) (hs : s < N)
    (card : Nat.card (projectedInertia q χ) = m) :
    (∀ g ∈ inertia q, s ∣ label q χ g) ∧
    (∃ τ ∈ inertia q, label q χ τ = s) := by
  let A := projectedInertia q χ
  have idx : A.index = s := by
    apply Nat.mul_right_cancel hm
    rw [← h,← card,A.index_mul_card,Nat.card_fin]
  constructor
  · intro g hg
    let b := χ (ofMul (loc q g))
    have hb : b ∈ A := AddSubgroup.mem_map.mpr ⟨ofMul g,hg,rfl⟩
    have hz : m • b = 0 := by
      rw [← card]
      exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨b,hb⟩ : A)))
    have e : (b.val : Fin N) = b := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt b.isLt])
    have hd : N ∣ b.val * m := Fin.natCast_eq_zero.mp (by
      rw [Nat.cast_mul,e,mul_comm,← nsmul_eq_mul,hz])
    conv_lhs at hd => rw [h]
    exact Nat.dvd_of_mul_dvd_mul_right hm hd
  · have hs' := A.nsmul_index_mem 1
    rw [idx,nsmul_eq_mul,mul_one] at hs'
    obtain ⟨g,hg,he⟩ := AddSubgroup.mem_map.mp hs'
    refine ⟨g.toMul,hg,?_⟩
    change (χ (ofMul (loc q g.toMul))).val = _
    change χ (ofMul (loc q g.toMul)) = (s : Fin N) at he
    rw [he,Fin.val_natCast,Nat.mod_eq_of_lt hs]

variable {J k : Type} [CommRing J] [StarRing J] [Field k] (C : Data J k N)

/-- Any two arithmetic Frobenius lifts give the same root-of-unity test. -/
theorem frobenius_independent (h : N = s*m) (hm : 0 < m) (hs : s < N)
    (card : Nat.card (projectedInertia q χ) = m) (prim : IsPrimitiveRoot C.u N)
    {f f' : GLoc q} (hf : Froben q f) (hf' : Froben q f') :
    (C.u ^ label q χ f')^m = 1 ↔ (C.u ^ label q χ f)^m = 1 := by
  let D := Curve.arithmetic_degree q f hf
  have hi : f⁻¹ * f' ∈ inertia q := by
    rw [← D.trivial,map_mul,map_inv,D.frob,
      show D.d f' = Multiplicative.ofAdd 1 from (Curve.arithmetic_degree q f' hf').frob,
      inv_mul_cancel]
  have ht := (order_test C h hm prim _).mpr ((inertia_labels q χ h hm hs card).1 _ hi)
  have he := lift_test C χ m (loc q f) (loc q (f⁻¹*f')) ht
  rw [← map_mul,mul_inv_cancel_left] at he
  exact he

end Labels
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.inertia_tate
#print axioms ECPoints.PowerLocal.ordinary_congr
#print axioms ECPoints.PowerLocal.frobenius_independent
