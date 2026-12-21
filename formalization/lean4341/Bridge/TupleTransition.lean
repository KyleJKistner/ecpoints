import Bridge.TupleTorsion
/-!
# Adjacent powers of the tuple isogeny

On the geometric kernels use inclusion and multiplication by π.
On the auxiliary sources use π and p respectively. This permits
lowering the actual Weil pairing before passing to cohomology.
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
variable {C : Type*} [AddCommGroup C]
variable {m : ℕ}
local notation "T" => tor A (period p m)
local notation "W" => source p A m
local notation "L" => level p A m
local notation "W'" => source p A (m+1)
local notation "L'" => level p A (m+1)

def incl : L →+ L' :=
  (level p A m).subtype.codRestrict _ fun x => by
    apply AddMonoidHom.mem_ker.mpr
    change (pi p A ^ (m+1)) x.val = 0
    rw [pow_succ',mul_apply,show (pi p A ^ m) x.val = 0 from x.property,map_zero]

def lower : L' →+ L :=
  ((pi p A).comp (level p A (m+1)).subtype).codRestrict _ fun x => by
    apply AddMonoidHom.mem_ker.mpr
    change (pi p A ^ m) (pi p A x.val) = 0
    rw [← mul_apply,← pow_succ]
    exact x.property

lemma incl_val (x : L) : (incl x).val = x.val := rfl
lemma lower_val (x : L') : (lower x).val = pi p A x.val := rfl
lemma incl_inj : Function.Injective (incl (p := p) (A := A) (m := m)) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : L' => z.val) h)

lemma H_step : H p A (m+1) = H p A m * factor p A := by
  rw [H,H,D,D,pow_succ _ (m+1),mul_assoc]

lemma D_step : D p A (m+1) * pi p A = D p A m * (p : AddMonoid.End M) := by
  rw [D,D,pow_succ _ (m+1),mul_assoc,factor_pi]

lemma H_lower (x : M) : pi p A (H p A (m+1) x) = H p A m (p • x) := by
  have hc : Commute (pi p A) (H p A (m+1)) :=
    (Commute.refl _).mul_right (comm_factor.pow_right _)
  rw [← mul_apply,hc.eq,H_step,mul_assoc,factor_pi,mul_apply,AddMonoid.End.natCast_apply]

lemma H_incl (x : M) : H p A (m+1) (pi p A x) = H p A m (p • x) := by
  rw [← mul_apply,H_step,mul_assoc,factor_pi,mul_apply,AddMonoid.End.natCast_apply]

omit [NeZero p] in
lemma period_step : period p (m+1) = p * period p m := pow_succ' p _

omit [NeZero p] in
lemma reduce_exists (x : W') : ∃ y : W, up y = p • up x := by
  apply up_image
  rw [← mul_nsmul,← period_step,up_killed]

def reduce (x : W') : W := (reduce_exists x).choose

omit [NeZero p] in
lemma up_reduce (x : W') : up (reduce x) = p • up x := (reduce_exists x).choose_spec

omit [NeZero p] in
lemma reduce_val (x : W') (i : Fin p) : ((reduce x).val i).val = p • (x.val i).val :=
  congrFun (congrArg Subtype.val (up_reduce x)) i

omit [NeZero p] in
lemma reduce_onto (hp : Function.Surjective (fun x : M => p • x)) (x : W) :
    ∃ y : W', reduce y = x := by
  obtain ⟨y,hy⟩ := hp (up x)
  have h : period p (m+1) • y = 0 := by
    rw [period_step,mul_nsmul,show p • y = up x from hy,up_killed]
  obtain ⟨z,hz⟩ := up_image h
  exact ⟨z,up_inj ((up_reduce z).trans ((congrArg (p • ·) hz).trans hy))⟩

lemma lower_project (x : W') : lower (project x) = project (reduce x) := by
  apply Subtype.ext
  rw [lower_val,project_val,project_val,H_lower,up_reduce]

lemma incl_project (x : W') :
    incl (project (reduce x)) = project (pi p (tor A (period p (m+1))) x) := by
  apply Subtype.ext
  rw [incl_val,project_val,project_val,up_reduce]
  exact (H_incl (up x)).symm.trans (congrArg (H p A (m+1)) (map_pi up up_rot x).symm)

lemma reduce_D (x : W') :
    reduce (D p _ m x) = D p _ m (reduce x) := by
  apply up_inj
  erw [up_reduce,map_D up up_rot,map_D up up_rot,up_reduce,map_nsmul]

lemma J_incl (x : L) (n : ℕ) :
    ((-shift p A (m+1)) ^ n) (incl x) = incl (((-shift p A m) ^ n) x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply,mul_apply,ih]
    rfl

end TupleLevel
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.TupleLevel.incl_project
#print axioms ECPoints.PadicChart.TupleLevel.lower_project
#print axioms ECPoints.PadicChart.TupleLevel.reduce_onto
