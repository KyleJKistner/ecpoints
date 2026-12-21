import Bridge.LocalTupleKummer

/-!
# A weighted lift from the residual Kummer image to p-torsion tuples

For a primitive x in the zero-sum tuples choose p·y = x. The differences
of P = (rotation−1)y under the twisted action are p-torsion tuples.
Their zeroth moment vanishes and their first moment recovers the
specified cocycle, exactly at the representative level.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast Fin.CommRing ECPoints.Tate

namespace Twist
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "V" => Leaf p
local notation "k" => ZMod p
local notation "I" => Fin p.val
local notation "Z" => placeCycles (localRep E p q) (𝓝)


lemma as_val (i : I) : (i.val : k) = ZMod.finEquiv p.val i := by
  rw [← map_natCast (ZMod.finEquiv p.val),Fin.cast_val_eq_self]

lemma telescope {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A] (y : Tuples n A) :
    (∑ i : Fin n, i.val • (y.val (i+1) - y.val i)) = n • y.val 0 := by
  let f (j : ℕ) := j • y.val (j : Fin n)
  have h := Finset.sum_range_sub f n
  rw [Finset.sum_range] at h
  have e (i : Fin n) : f (i.val+1) - f i.val =
      i.val • (y.val (i+1)-y.val i) + y.val (i+1) := by
    simp only [f,Nat.cast_add,Fin.cast_val_eq_self,Nat.cast_one,add_smul,one_smul,smul_sub]
    abel
  have zero : ∑ i, y.val (i+1) = 0 :=
    (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) y.val).trans y.property
  simp only [e,Finset.sum_add_distrib,zero,add_zero] at h
  simpa only [f,Fin.natCast_self,zero_smul,sub_zero] using h

structure Witness (z : Z) where
  point : I → localGeom E q
  a : GLoc q → I → V
  motion : ∀ g i, localAction E q g (point (i - χ (.ofMul g))) =
    point i + localEmbed E p q (a g i)
  total : ∀ g, ∑ i, a g i = 0
  moment : ∀ g, ∑ i, ZMod.finEquiv p.val i • a g i = z.val g

lemma divide_tuple (x : Tuples p.val (localGeom E q)) :
    ∃ y, p.val • y = x := by
  let C := (Tate.model p).C
  let hp := (Tate.data E p).prime
  let := tupleModule C hp (localGeom E q)
  exact (tupleModel C hp (localGeom E q)).divisible
    ((Reef.geometry.fibrous (spread E (QL q))).divide p.property.ne_zero) x

theorem witness (z : Z) (hz : (placeBoundaries _ _).mkQ z ∈ space E p q χ) :
    Nonempty (Witness E p q χ z) := by
  obtain ⟨x,hx⟩ := (principal E p q χ z).mp hz
  obtain ⟨y,hy⟩ := divide_tuple E p q x
  let d (g : GLoc q) := localU E p q χ g y - y
  have hd (g : GLoc q) (i : I) : p.val • (d g).val i = localEmbed E p q (z.val g) := by
    change (p.val • (localU E p q χ g y - y)).val i = _
    rw [smul_sub,← map_nsmul,hy]
    exact hx g i
  let b (g : GLoc q) := phi E p q (d g)
  have killed (g : GLoc q) (i : I) : p.val • (b g).val i = 0 := by
    rw [show (b g).val i = _ from phi_apply E p q (d g) i,smul_sub,hd,hd,sub_self]
  choose a ha using fun g i => embed_full E p q _ (killed g i)
  refine ⟨⟨(phi E p q y).val,a,?_,?_,?_⟩⟩
  · intro g i
    rw [ha]
    change (localU E p q χ g (phi E p q y)).val i = _ + (phi E p q (d g)).val i
    have he : phi E p q (d g) = localU E p q χ g (phi E p q y) - phi E p q y := by
      unfold d
      rw [map_sub]
      change rotate _ _ (localU E p q χ g y) - localU E p q χ g y - _ =
        localU E p q χ g (rotate _ _ y - y) - _
      rw [map_sub,localU,commute]
    rw [he]
    rw [add_comm]
    exact (sub_add_cancel _ _).symm
  · intro g
    apply Curve.embed_injective E p q
    rw [map_sum,map_zero]
    simp only [ha]
    exact (b g).property
  · intro g
    apply Curve.embed_injective E p q
    simp only [← as_val,Nat.cast_smul_eq_nsmul,map_sum,map_nsmul,ha]
    exact (telescope (d g)).trans (hd g 0)

namespace Witness
variable {E p q χ} {z : placeCycles (localRep E p q) (𝓝)} (P : Witness E p q χ z)

lemma lc (h : LC₁ (𝓝) (fun g => χ (.ofMul g))) : IsLocallyConstant P.a := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have he : ∀ᶠ g' in 𝓝 g, ∀ i, localAction E q g' (P.point i) =
      localAction E q g (P.point i) := eventually_all.mpr fun _ =>
    (local_orbit E q _).eventually_eq g
  filter_upwards [h g,he] with g' hg' hg
  funext i
  apply Curve.embed_injective E p q
  apply add_left_cancel (a := P.point i)
  rw [← P.motion,← P.motion,hg',hg]

lemma step (g h : GLoc q) (i : I) :
    localEmbed E p q (P.a (g*h) i) =
      localEmbed E p q (P.a g i) +
        localEmbed E p q (localRep E p q g (P.a h (i - χ (.ofMul g)))) := by
  have e : χ (.ofMul (g*h)) = χ (.ofMul g) + χ (.ofMul h) := map_add χ _ _
  apply add_left_cancel (a := P.point i)
  rw [← P.motion,e,sub_add_eq_sub_sub,map_mul]
  change localAction E q g (localAction E q h _) = _
  rw [P.motion h,map_add,P.motion,embed_action,add_assoc]

end Witness
end Twist
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.witness
#print axioms ECPoints.PadicChart.Twist.Witness.step
