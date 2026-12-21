import Bridge.RelativeOrder
import Bridge.RelativeRotation
import Bridge.RelativePrimitive

/-!
# The cyclotomic action on primary relative tuple Selmer groups

The relation Φ_{p^(a+1)}(T) = 0 follows from the sum over the kernel of
reduction to order p^a, for T the forward rotation. The integral action
extends to the completed coefficient ring on the primary classes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 7200
namespace ECPoints.RelativeTwist
open Selmer KummerPreimage Primitive FibreSubgroup
open Function Filter Topology
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.PrimePowerSwitch
open scoped Fin.CommRing Classical

variable (E : WeierstrassCurve ℚ) (p : Nat.Primes) (a : ℕ)
local notation "N" => p.val^(a+1)
local notation "B" => kernel (pow_succ p.val a)
variable (χ : Additive GQ →+ Fin (p.val ^ (a+1)))
local notation "V" => sel (B) E p χ
local notation "T" => rotation (B) E p χ 1

section Primary
variable {D : Type} [AddCommGroup D] (H : AddSubgroup D) [Fintype H]
  (α : Additive GQ →+ D)

theorem sel_primary (x : sel H E p α) : ∃ n : ℕ, p.val ^ n • x = 0 := by
  have prim (y : torsion H E p) : ∃ n : ℕ, (p.val : ℤ) ^ n • y = 0 := by
    obtain ⟨n,hn⟩ := y.property
    exact ⟨n,by rw [← Nat.cast_pow,natCast_zsmul]; exact Subtype.ext hn⟩
  obtain ⟨z,hz⟩ := (boundaries (rep H E p α) (𝓝)).mkQ_surjective x.val
  obtain ⟨n,hn⟩ := Wild.bounded (PadicChart.Twist.compact GQ) prim z.property.1
  refine ⟨n,Subtype.ext ?_⟩
  change p.val ^ n • x.val = 0
  rw [← hz,← map_nsmul,← Nat.cast_smul_eq_nsmul ℤ,Nat.cast_pow,
    show (p.val : ℤ) ^ n • z = 0 from Subtype.ext (funext hn),map_zero]

end Primary

section Powers

variable {n : ℕ} [NeZero n] (H : AddSubgroup (Fin n)) [Fintype H]
  (α : Additive GQ →+ Fin n)

theorem rotation_pow (m : ℕ) (x : sel H E p α) :
    ((rotation H E p α 1) ^ m) x = rotation H E p α (m : Fin n) x := by
  induction m with
  | zero =>
    rw [pow_zero (rotation H E p α 1)]
    exact (rotation_zero H E p α x).symm
  | succ m ih =>
    rw [pow_succ' (rotation H E p α 1) m]
    change rotation H E p α 1 (((rotation H E p α 1) ^ m) x) = _
    rw [ih, Nat.cast_succ,add_comm (m : Fin n),rotation_add]

end Powers

include χ in
theorem rotation_rel : rel p.val (p.val^a) (rotation (B) E p χ 1) = 0 := by
  apply AddMonoidHom.ext
  intro x
  change rel p.val (p.val^a) (T) x = 0
  unfold rel geom
  rw [end_sum,Finset.sum_range]
  have h := rotation_sum (B) E p χ x
  rw [← Equiv.sum_comp (kernelIndex (pow_succ p.val a))
    (fun b : B => rotation (B) E p χ b.val x)] at h
  simpa only [← pow_mul,rotation_pow,kernel_val] using h
variable (K : Coef.Model p.val (p.val ^ (a+1)))
local notation "C" => K.C
local notation "hp" => Iff.mpr (Nat.irreducible_iff_nat_prime p.val) p.property
local notation "hN" => (rfl : (N) = p.val ^ (a+1))

@[instance_reducible] def selOrder : Module (C).order (V) :=
  orderModule (C) (hp) (hN) K.primitive (T) (rotation_rel E p a χ)

@[instance_reducible] def selModule : Module K.A (V) :=
  letI := selOrder E p a χ K
  Completion.module (C) (hp) (hN) K.primitive (Nat.card_zmod _)
    (sel_primary E p (B) χ)

theorem scalar_root (x : V) :
    letI := selModule E p a χ K
    (C).u • x = (T) x := by
  let := selOrder E p a χ K
  let := selModule E p a χ K
  exact (Completion.scale (C) (hp) (hN) K.primitive (Nat.card_zmod _)
    (sel_primary E p (B) χ) (C).rootInOrder x).trans
      (order_root (C) (hp) (hN) K.primitive (T) (rotation_rel E p a χ) x)

theorem scalar_primary (x : V) :
    letI := selModule E p a χ K
    ∃ n : ℕ, (C).π ^ n • x = 0 := by
  let := selOrder E p a χ K
  exact Completion.primary (C) (hp) (hN) K.primitive (Nat.card_zmod _)
    (sel_primary E p (B) χ) x

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.sel_primary
#print axioms ECPoints.RelativeTwist.rotation_rel
#print axioms ECPoints.RelativeTwist.scalar_root
#print axioms ECPoints.RelativeTwist.scalar_primary
