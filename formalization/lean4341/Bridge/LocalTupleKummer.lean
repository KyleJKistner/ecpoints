import Bridge.LocalTupleChart
import Bridge.IsogenyImage
import Bridge.KummerHalf

/-!
# Kummer dimensions of actual cyclic twists at every finite place

The geometric isogeny is rotation minus one on the zero-sum tuple
model. Its kernel is the diagonal copy of E[p]. No restriction on
the reduction type or the local character enters the dimension formula.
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
open scoped Fin.NatCast ECPoints.Tate

namespace Twist
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (χ : Additive (GLoc q) →+ Fin p.val) (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))
local notation "V" => Leaf p
local notation "k" => ZMod p
local notation "B" => Tuples p.val (localGeom E q)
local notation "Y" => rational (localU E p q χ)

open Module

def diag : KummerPreimage.Embedding (localRep E p q) (localU E p q χ) where
  i := AddMonoidHom.mk' (fun v => ⟨fun _ => localEmbed E p q v, by
    change ∑ _ : Fin p.val, localEmbed E p q v = 0
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,embed_killed]⟩)
    (fun x y => Subtype.ext (funext fun _ => map_add _ x y))
  injective x y h := Curve.embed_injective E p q (congrFun (congrArg Subtype.val h) 0)
  act g v := Subtype.ext (funext fun _ => embed_action E p q g v)

lemma diag_apply (v : V) (i : Fin p.val) :
    ((diag E p q χ).i v).val i = localEmbed E p q v := rfl

def phi : AddMonoid.End B := rotate p.val _ - 1

omit [E.IsElliptic] in
lemma phi_apply (x : B) (i : Fin p.val) :
    (phi E p q x).val i = x.val (i+1) - x.val i := rfl

section Integral
variable {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p.val) p.val)
  (hp : Irreducible p.val)

omit [E.IsElliptic] in
lemma as_scalar (x : B) :
    letI := tupleModule C hp (localGeom E q)
    phi E p q x = C.uniformInOrder • x := by
  let := tupleModule C hp (localGeom E q)
  change rotate _ _ x - x = (C.rootInOrder - 1) • x
  rw [sub_smul,one_smul,tuple_root C hp]

include C hp in
lemma onto : Function.Surjective (phi E p q) := by
  let := tupleModule C hp (localGeom E q)
  let U := tupleModel C hp (localGeom E q)
  have h := C.isogeny_surj hp (Nat.card_zmod p.val) (U.divisible
    ((Reef.geometry.fibrous (spread E (QL q))).divide p.property.ne_zero))
  intro x
  obtain ⟨y,hy⟩ := h x
  exact ⟨y,(as_scalar E p q C hp y).trans hy⟩

include C hp in
lemma full (x : B) (hx : phi E p q x = 0) : ∃ v, (diag E p q χ).i v = x := by
  let := tupleModule C hp (localGeom E q)
  let U := tupleModel C hp (localGeom E q)
  let s := Nat.card_zmod p.val
  have h : x ∈ ((C.integralOrder hp s).isogeny B).ker :=
    AddMonoidHom.mem_ker.mpr ((as_scalar E p q C hp x).symm.trans hx)
  have hz : p.val • x.val 0 = 0 := AddMonoidHom.mem_ker.mp (U.evaluate hp s ⟨x,h⟩).property
  obtain ⟨v,hv⟩ := embed_full E p q _ hz
  exact ⟨v,Subtype.ext (funext fun i => hv.trans ((U.fixed_iff hp s x).mp h i).symm)⟩
end Integral

def division : Wild.Division (0 : k) (𝓝) (diag E p q χ) where
  φ := phi E p q
  onto := onto E p q (Tate.model p).C (Tate.data E p).prime
  commute g x := by
    change rotate _ _ (localU E p q χ g x) - localU E p q χ g x =
      localU E p q χ g (rotate _ _ x - x)
    rw [map_sub,localU,commute]
  orbit := orbit E p q χ lc
  scalar v := by
    rw [zero_smul,map_zero]
    apply Subtype.ext
    exact funext fun _ => sub_self _
  kernel := full E p q χ (Tate.model p).C (Tate.data E p).prime
  primary x := ⟨1,by rw [pow_one,zero_smul]⟩

abbrev rationalPhi := (division E p q χ lc).rationalMap

lemma power (n : ℕ) (x : Y) :
    ((rationalPhi E p q χ lc ^ n) x).val = (phi E p q ^ n) x.val := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact congrArg (phi E p q) ih

theorem associated :
    ∃ u : Y ≃+ Y, ∀ x, (rationalPhi E p q χ lc ^ (p.val-1)) x = p.val • u x := by
  let C := (Tate.model p).C
  let h := (Tate.data E p).prime
  let := tupleModule C h (localGeom E q)
  have lin (g : GLoc q) (s : C.order) (x : B) :
      localU E p q χ g (s • x) = s • localU E p q χ g x := by
    refine C.commute_order _ ?_ _ _
    intro z
    rw [tuple_root C h,tuple_root C h]
    exact commute _ _ _ _
  obtain ⟨u,hu⟩ := C.order_unit h (Nat.card_zmod _)
  let a (s : C.order) (x : Y) : Y := ⟨s • x.val,fun g => by rw [lin,x.property g]⟩
  let v : Y ≃+ Y := {
    toFun := a u
    invFun := a ↑u⁻¹
    left_inv := fun x => Subtype.ext (show (↑u⁻¹ : C.order) • (u : C.order) • x.val = x.val by
      rw [← mul_smul,Units.inv_mul,one_smul])
    right_inv := fun x => Subtype.ext (show (u : C.order) • (↑u⁻¹ : C.order) • x.val = x.val by
      rw [← mul_smul,Units.mul_inv,one_smul])
    map_add' _ _ := Subtype.ext (smul_add _ _ _) }
  have pow (n : ℕ) (x : B) : (phi E p q ^ n) x = C.uniformInOrder ^ n • x := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_smul]
      exact (as_scalar E p q C h _).trans (congrArg (C.uniformInOrder • ·) ih)
  refine ⟨v,fun x => Subtype.ext ?_⟩
  rw [power,pow,hu,mul_smul,Nat.cast_smul_eq_nsmul]
  rfl

def pointLattice : PointLattice Y p.val (if q.val = p.val then 1 else 0) := by
  let h := exists_local E p q χ lc
  have := h.choose_spec.1
  exact PointLattice.ofChart h.choose h.choose_spec.2.some (Tate.data E p).prime
    (Tate.data E q).prime (Bridge.uniform _) PadicInt.toZMod (kill q) (Nat.card_zmod _)

lemma same_prime :
    (if q.val = p.val then 1 else 0 : ℕ) = (if q = p then 1 else 0) :=
  if_congr ⟨Subtype.ext,fun h => congrArg Subtype.val h⟩ rfl rfl

theorem phi_index (n : ℕ) :
    let f := rationalPhi E p q χ lc
    Finite (f ^ n).ker ∧ Finite (Index.cokernel (f ^ n)) ∧
      Index.index (f ^ n) = p.val ^ ((if q = p then 1 else 0)*n) * Nat.card (f ^ n).ker := by
  intro f
  rw [← same_prime]
  exact Uniform.index_power (pointLattice E p q χ lc) p.property.one_lt f
    (associated E p q χ lc) n

abbrev rawSpace := Wild.kummer (diag E p q χ) (𝓝)

def space : Submodule k (classesAt E p q) :=
  (AddSubgroup.toZModSubmodule p.val (rawSpace E p q χ)).map
    (archiveEquiv (localRep E p q)).symm.toLinearMap

lemma mem_space (x : classesAt E p q) :
    x ∈ space E p q χ ↔ archiveEquiv (localRep E p q) x ∈ rawSpace E p q χ := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    change archiveEquiv (localRep E p q) ((archiveEquiv (localRep E p q)).symm y) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact hy
  · exact fun h => ⟨_,h,(archiveEquiv _).symm_apply_apply x⟩

lemma principal (z : placeCycles (localRep E p q) (𝓝)) :
    (placeBoundaries _ _).mkQ z ∈ space E p q χ ↔
      ∃ x : B, ∀ g i, localAction E q g (x.val (i - χ (.ofMul g))) - x.val i =
        localEmbed E p q (z.val g) := by
  rw [mem_space,archiveEquiv_mk]
  change (boundaries _ _).mkQ z ∈ Wild.kummer _ _ ↔ _
  refine (Wild.mem_kummer (E := diag E p q χ) (N := (𝓝)) z).trans ?_
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,fun g i => congrFun (congrArg Subtype.val (congrFun hx g)) i⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,funext fun g => Subtype.ext (funext fun i => hx g i)⟩

def rawEquiv : rawSpace E p q χ ≃+ space E p q χ :=
  let e := (archiveEquiv (localRep E p q)).symm
  (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (AddSubgroup.toZModSubmodule p.val (rawSpace E p q χ))).toAddEquiv

def pointsEquiv : Index.cokernel (rationalPhi E p q χ lc) ≃+ space E p q χ :=
  (Uniform.imageEquiv (division E p q χ lc)).trans (rawEquiv E p q χ)

include lc in
theorem space_size :
    Nat.card (space E p q χ) =
      p.val ^ (if q = p then 1 else 0 : ℕ) * Nat.card (Representation.invariants (localRep E p q)) := by
  rw [← Nat.card_congr (rawEquiv E p q χ).toEquiv,← same_prime]
  exact Uniform.kummer_card (division E p q χ lc) (pointLattice E p q χ lc)
    p.property.one_lt (associated E p q χ lc)

include lc in
theorem dimension : finrank k (space E p q χ) =
    finrank k (Representation.invariants (localRep E p q)) + if q = p then 1 else 0 := by
  have := finite_at E p q
  have h := space_size E p q χ lc
  have r : Nat.card (Representation.invariants (localRep E p q)) =
      p.val ^ finrank k (Representation.invariants (localRep E p q)) := by
    rw [Module.natCard_eq_pow_finrank (K := k),Nat.card_zmod]
  rw [r,Module.natCard_eq_pow_finrank (K := k),Nat.card_zmod,mul_comm,← pow_add] at h
  exact Nat.pow_right_injective p.property.two_le h

include lc in
theorem half (hp : 3 ≤ p.val) :
    finrank k (classesAt E p q) = 2 * finrank k (space E p q χ) := by
  rw [dimension E p q χ lc,← kummer_rank,kummer_half E p q hp]

include lc in
theorem positive_rank (hp : 3 ≤ p.val) :
    finrank k (space E p q χ) = finrank k (localSecond E p q) + if q = p then 1 else 0 := by
  rw [dimension E p q χ lc,← kummer_rank,← kummer_image]
  exact kummer_positive_rank E p q hp

end Twist
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.phi_index
#print axioms ECPoints.PadicChart.Twist.pointsEquiv
#print axioms ECPoints.PadicChart.Twist.principal
#print axioms ECPoints.PadicChart.Twist.dimension
#print axioms ECPoints.PadicChart.Twist.half
