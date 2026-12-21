import Bridge.TupleTransition
/-!
# The column convention of the archived division tower

j is the zeroth spike minus its translate. The column F^m j(T_m)
matches the factor and embedding used by FrameConvert. Pairing a
single spike difference against a tuple reads its π-difference at −1.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology
open Selmer.SwitchRing.Frame.Arithmetic
open scoped Fin.CommRing Fin.NatCast
namespace TupleLevel
variable {p : ℕ} [NeZero p] {A : Type*} [AddCommGroup A]
local notation "M" => Tuples p A
local notation "R" => rotate p A
variable {m : ℕ}
local notation "T" => tor A (period p m)
local notation "W" => source p A m
local notation "L" => level p A m
local notation "W'" => source p A (m+1)
local notation "L'" => level p A (m+1)

variable (p A) in
def spikeMap : A →+ M :=
  AddMonoidHom.mk' (fun x => ⟨Augment.diff x,Augment.diff_zero x⟩) (fun x y => by
    apply Subtype.ext
    funext i
    change Augment.diff (x+y) i = Augment.diff x i + Augment.diff y i
    simp only [Augment.diff,Augment.spike]
    split_ifs <;> abel)

lemma spike_apply (x : A) (i : Fin p) : (spikeMap p A x).val i =
    (if i = 0 then x else 0) - (if i+1 = 0 then x else 0) := rfl

lemma up_spike (x : tor A (period p m)) :
    up (spikeMap p _ x) = spikeMap p A x.val := by
  apply Subtype.ext
  funext i
  change ((spikeMap p _ x).val i).val = _
  simp only [spike_apply,AddSubgroup.coe_sub]
  split_ifs <;> rfl

lemma product_spike {C : Type*} [AddCommGroup C] (e : A →+ A →+ C) (x : A) (y : M) :
    product p e (spikeMap p A x) y = e x ((pi p A y).val (-1)) := by
  have h (i : Fin p) :
      e ((spikeMap p A x).val i) (y.val i) =
      (if i = 0 then e x (y.val i) else 0) - (if i = -1 then e x (y.val i) else 0) := by
    simp only [spike_apply,map_sub,AddMonoidHom.sub_apply,add_eq_zero_iff_eq_neg]
    split_ifs <;> simp
  rw [product_apply,pi_apply,neg_add_cancel,map_sub]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma cancel_power (m : ℕ) : (pi p A ^ m) * (factor p A ^ m) = ↑(p^m : ℕ) := by
  rw [← comm_factor.mul_pow,pi_factor,Nat.cast_pow]

lemma cancel_power' (m : ℕ) : (factor p A ^ m) * (pi p A ^ m) = ↑(p^m : ℕ) := by
  rw [← comm_factor.symm.mul_pow,factor_pi,Nat.cast_pow]

lemma level_pow (x : L) : (p^m : ℕ) • x.val = 0 := by
  rw [← AddMonoid.End.natCast_apply,← cancel_power',mul_apply,
    show (pi p A ^ m) x.val = 0 from x.property,map_zero]

def column : tor A (p^m) →+ L :=
  AddMonoidHom.mk' (fun x => ⟨(factor p A ^ m) (spikeMap p A x.val),
    AddMonoidHom.mem_ker.mpr (by
      erw [← mul_apply,cancel_power,AddMonoid.End.natCast_apply,← map_nsmul,killed,map_zero])⟩)
    (fun x y => Subtype.ext (map_add ((factor p A ^ m).comp (spikeMap p A)) x.val y.val))

lemma column_val (x : tor A (p^m)) : (column x).val = (factor p A ^ m) (spikeMap p A x.val) :=
  rfl

lemma proj_column (x : tor A (period p m)) (y : tor A (p^m)) (h : p • x.val = y.val) :
    project (spikeMap p _ x) = column y := by
  have he : H p A m = (p : AddMonoid.End M) * factor p A ^ m := by
    rw [H,D,pow_succ',← mul_assoc,pi_factor]
  apply Subtype.ext
  erw [project_val,up_spike,column_val,he,mul_apply,AddMonoid.End.natCast_apply,
    ← map_nsmul,← map_nsmul,h]

section Archive
variable {J k : Type} [CommRing J] [StarRing J] [Field k]
  (C : Selmer.Cyclo.Data J k p) (hp : Irreducible p)

lemma pi_scalar (x : M) :
    letI := tupleModule C hp A
    pi p A x = C.uniformInOrder • x := by
  let := tupleModule C hp A
  change R x - x = (C.rootInOrder - 1) • x
  rw [sub_smul,one_smul,tuple_root C hp]

lemma factor_scalar (surj : Function.Surjective (pi p A)) (x : M) :
    letI := tupleModule C hp A
    factor p A x = Augment.factor C • x := by
  let := tupleModule C hp A
  obtain ⟨y,rfl⟩ := surj x
  rw [← mul_apply,factor_pi,AddMonoid.End.natCast_apply,pi_scalar C hp,
    ← mul_smul,mul_comm,Augment.factor_mul,Nat.cast_smul_eq_nsmul]

lemma column_archive (surj : Function.Surjective (pi p A)) (x : tor A (p^m)) :
    letI := tupleModule C hp A
    (column x).val = Augment.factor C ^ m • (tupleModel C hp A).embed x.val := by
  let := tupleModule C hp A
  let u := tupleModel C hp A
  have h : u.embed x.val = spikeMap p A x.val := Subtype.ext (u.coord_embed _)
  have step (n : ℕ) (z : M) :
      (factor p A ^ n) z = Augment.factor C ^ n • z := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_smul]; rfl
    | succ n ih =>
      rw [pow_succ',mul_apply,pow_succ',mul_smul,factor_scalar C hp surj,ih]
  rw [column_val,step,← h]

end Archive
end TupleLevel
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.TupleLevel.product_spike
#print axioms ECPoints.PadicChart.TupleLevel.column_archive
