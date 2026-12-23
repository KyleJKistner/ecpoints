import MRField.Release.Selmer.Subcomplex
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Residual duality by a cochain chase

We only need injectivity in degree two. For positive conditions with
vanishing second cohomology, first move a fibre cycle to compact support.
The discrepancy between testing on fibre cycles and on global cycles is
a functional of the local restriction. Local duality and maximal isotropy
identify it with a positive class. Subtract the corresponding compact
boundary in the fibre and apply ordinary compact support duality.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.ResidualRows
open Filter Primitive Bar Boundary RawFibre Subcomplex

variable {k : Type*} [Field k]

/-- Linear extension on the range of a differential. No finite-rank
hypotheses on the spaces of cochains are needed. -/
theorem factor {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module k X] [Module k Y] (d : X →ₗ[k] Y) (p : X →ₗ[k] k)
    (hp : ∀ x, d x = 0 → p x = 0) : ∃ e : Y →ₗ[k] k, ∀ x, e (d x) = p x := by
  let q := (LinearMap.ker d).liftQ p (fun x h => hp x h)
  obtain ⟨e, he⟩ := (q.comp d.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨e, fun x => ?_⟩
  have eq := LinearMap.congr_fun he (d.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Submodule.subtype_apply, LinearMap.quotKerEquivRange_apply_mk, q,
    Submodule.liftQ_apply] using! eq

variable {V Γ S : Type*} [AddCommGroup V] [Module k V] [Group Γ]
  (A : Sites Γ S) (L : Γ →* Module.End k V)

abbrev AtOne (V : Type*) := ∀ v, A.D v → V

def res (x : Γ → V) : AtOne A V := fun v => x ∘ A.loc v
def bd (w : S → V) : AtOne A V := fun v => d0 (L.comp (A.loc v)) (w v)
def ld (a : AtOne A V) : A.Local V := fun v => d1 (L.comp (A.loc v)) (a v)
def put : AtOne A V →ₗ[k] Two A V where
  toFun h := (0,0,h)
  map_add' a b := by simp
  map_smul' r a := by simp

variable (X : Submodule k (One A V)) (Y : Submodule k (Two A V))
  (N : Γ → Filter Γ) (M : ∀ v, A.D v → Filter (A.D v))
  (U : Submodule k (AtOne A V))

def Cycle (a : AtOne A V) : Prop := (∀ v, LC₁ (M v) (a v)) ∧ ld A L a = 0

/-- Degreewise inclusion of each summand and vanishing of H²(U).
There is no condition on the cohomology of the fibre here. -/
structure Shape : Prop where
  lift : ∀ x, LC₁ N x → ∀ a ∈ U, ∀ w, (x,a,w) ∈ X
  erase : ∀ z : Y, (∀ v, d2 (L.comp (A.loc v)) (z.val.2.1 v) = 0) →
    ∃ a ∈ U, ld A L a = z.val.2.1

variable [StarRing k] (f : Translation.Form k V) (tr : A.Top k →ₗ[k] k)

/-- The sum of the local Tate pairings using the given trace. -/
def tate (a h : AtOne A V) : k :=
  tr (0,fun v => cup11 f (L.comp (A.loc v)) (a v) (h v))

/-- Ordinary local duality, in just the direction used by the chase. -/
def LocalDuality : Prop :=
  ∀ ℓ : AtOne A V →ₗ[k] k, (∀ w, ℓ (bd A L w) = 0) →
    ∃ a, Cycle A L M a ∧ ∀ h, Cycle A L M h → tate A L f tr a h = ℓ h

/-- The annihilator of the image of positive cycles is contained in that
image in ordinary local cohomology. -/
def Maximal : Prop :=
  ∀ a, Cycle A L M a → (∀ b ∈ U, ld A L b = 0 → tate A L f tr a b = 0) →
    ∃ b ∈ U, ld A L b = 0 ∧ ∃ w, a = b + bd A L w

/-- Ordinary compact support duality. Neither the positive subcomplex nor
the Selmer fibre occurs in this hypothesis. -/
def CompactDuality : Prop :=
  ∀ (c : Γ → Γ → V) (h : AtOne A V), LC₂ N c → (∀ v, LC₁ (M v) (h v)) →
    d2 L c = 0 → (∀ v, d1 (L.comp (A.loc v)) (h v) =
      (fun g j => c (A.loc v g) (A.loc v j))) →
    (∀ x, LC₁ N x → d1 L x = 0 →
      tr (cup21 f L c x, fun v => cup11 f (L.comp (A.loc v)) (h v) (res A x v)) = 0) →
    ∃ g, LC₁ N g ∧ d1 L g = c ∧ ∃ w, res A g - bd A L w = h


omit [StarRing k] in
section
private theorem d1_zero : d1 L 0 = 0 := by funext g h; simp [d1]
private theorem ld_zero : ld A L 0 = 0 := funext fun _ => d1_zero _
private theorem bd_zero : bd A L 0 = 0 := by funext v g; simp [bd,d0]
private theorem res_zero : res A (0 : Γ → V) = 0 := rfl
omit [Group Γ] in
private theorem lc_zero : LC₁ N (0 : Γ → V) := fun _ => Eventually.of_forall fun _ => rfl

private theorem split_diff (x : Γ → V) (b : AtOne A V) (w : S → V)
    (hx : d1 L x = 0) (hb : ld A L b = 0) :
    diff A L (x,b,w) = put (k:=k) A (res A x - b - bd A L w) :=
  Prod.ext hx (Prod.ext hb rfl)

private theorem restrict_cycle
    (loc : ∀ v g, Tendsto (A.loc v) (M v g) (N (A.loc v g)))
    {x : Γ → V} (hx : LC₁ N x) (dx : d1 L x = 0) :
    Cycle A L M (res A x) := by
  refine ⟨fun v g => (loc v g).eventually (hx _), ?_⟩
  funext v g h
  have eq := congrFun (congrFun dx (A.loc v g)) (A.loc v h)
  simpa only [ld, res, d1, MonoidHom.comp_apply, Function.comp_apply, map_mul,
    Pi.zero_apply] using eq

end
private theorem vanishes (z : Two A V) (hz : z.2.1 = 0) (b : AtOne A V) (w : S → V) :
    tr (left A f L z (0,b,w)) = 0 := by
  suffices left A f L z (0,b,w) = 0 by rw [this,map_zero]
  apply Prod.ext
  · funext g h j; simp [left,cup21]
  · funext v g h; simp [left,cup11,cup20,hz]

private theorem compact_test (z : Two A V) (a : AtOne A V) (x : Γ → V) :
    tr (cup21 f L z.1 x, fun v =>
      cup11 f (L.comp (A.loc v)) ((z.2.2 - a) v) (res A x v)) =
    tr (left A f L z (x,0,0)) - tate A L f tr a (res A x) := by
  rw [tate, ← map_sub]
  apply congrArg tr
  apply Prod.ext
  · simp [left]
  · funext v g h
    simp only [left, cup11, cup20, res, Prod.snd_sub, Pi.sub_apply,
      Pi.add_apply, Pi.zero_apply, map_zero, f.zero_right, add_zero]
    rw [eq_sub_iff_add_eq, ← f.add, sub_add_cancel]

variable {A L X Y N M U f tr} {χ : Γ →* k} {B : Submodule k (V × (S → V))}
  (cont : Admissible A L X Y B f χ N M)
  (kill : Descends A χ tr N M)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  (stable : ∀ x : X, diff A L x.val ∈ Y)
  (shape : Shape A L X Y N U)
  (tateDual : LocalDuality A L M f tr)
  (lag : Maximal A L M U f tr)
  (pt : CompactDuality A L N M f tr)
  [TrivialStar k]

include cont kill sim in
/-- Lift the functional of a degree-two annihilator to all degree-two
tables. Its restriction to the correction term will measure the failure
of vanishing against arbitrary global tests. -/
private theorem extend_test (z : Y)
    (hz : ∀ x : X, restrict A L X Y stable x = 0 → tr (left A f L z.val x.val) = 0) :
    ∃ e : Two A V →ₗ[k] k, ∀ x : X, e (diff A L x.val) = tr (left A f L z.val x.val) := by
  let F := cont.evaluated kill sim stable
  let p : X →ₗ[k] k :=
    { toFun := F.P z
      map_add' := fun a b => F.P_add2 a b z
      map_smul' := fun r x => by rw [F.P_smul2, star_trivial]; rfl }
  exact factor ((linear A L).comp X.subtype) p (fun x h => hz x (Subtype.ext h))


include shape tateDual lag cont in
omit [TrivialStar k] in
private theorem local_correction (z : Y) (hz : z.val.2.1 = 0) (e : Two A V →ₗ[k] k)
    (he : ∀ x : X, e (diff A L x.val) = tr (left A f L z.val x.val)) :
    ∃ a : AtOne A V, (∃ y : X, diff A L y.val = put (k:=k) A (-a)) ∧
      ∀ x, LC₁ N x → d1 L x = 0 →
        tr (left A f L z.val (x,0,0)) = tate A L f tr a (res A x) := by
  let ℓ := e.comp (put (k:=k) A)
  have zero : ∀ b ∈ U, ld A L b = 0 → ∀ w, ℓ (b + bd A L w) = 0 := by
    intro b hb db w
    have eq := he ⟨(0,b,w),shape.lift 0 (lc_zero N) b hb w⟩
    change e (diff A L (0,b,w)) = tr (left A f L z.val (0,b,w)) at eq
    rw [vanishes A L f tr z.val hz, split_diff A L _ _ _ (d1_zero L) db,
      res_zero, zero_sub, ← neg_add', map_neg, map_neg, neg_eq_zero] at eq
    exact eq
  obtain ⟨a,ha,rep⟩ := tateDual ℓ (fun w => by
    simpa only [zero_add] using zero 0 U.zero_mem (ld_zero A L) w)
  obtain ⟨b,hb,db,w,eq⟩ := lag a ha (fun u hu du => by
    have lc := cont.plus ⟨(0,u,0),shape.lift 0 (lc_zero N) u hu 0⟩
    rw [rep u ⟨lc,du⟩]
    simpa only [bd_zero,add_zero] using zero u hu du 0)
  refine ⟨a,⟨⟨(0,b,w),shape.lift 0 (lc_zero N) b hb w⟩,?_⟩,?_⟩
  · change diff A L (0,b,w) = _
    rw [split_diff A L _ _ _ (d1_zero L) db, res_zero, zero_sub, eq, neg_add']
  · intro x hx dx
    have ht := he ⟨(x,0,0),shape.lift x hx 0 U.zero_mem 0⟩
    change e (diff A L (x,0,0)) = tr (left A f L z.val (x,0,0)) at ht
    rw [split_diff A L _ _ _ dx (ld_zero A L), bd_zero, sub_zero, sub_zero] at ht
    rw [rep _ (restrict_cycle A L N M cont.loc hx dx)]
    exact ht.symm


include cont shape pt in
omit [TrivialStar k] in
private theorem compact_boundary (z : Y) (hz : z.val.2.1 = 0)
    (dz : upper A L z.val = 0)
    (test : ∀ x, LC₁ N x → d1 L x = 0 →
      tr (cup21 f L z.val.1 x,fun v =>
        cup11 f (L.comp (A.loc v)) (z.val.2.2 v) (res A x v)) = 0) :
    ∃ x : X, diff A L x.val = z.val := by
  have hc := closed A L dz
  obtain ⟨g,hg,dg,w,hw⟩ := pt z.val.1 z.val.2.2 (cont.two z) (cont.corr z)
    hc.1 (fun v => by simpa only [hz, Pi.zero_apply, sub_zero] using hc.2 v) test
  refine ⟨⟨(g,0,w),shape.lift g hg 0 U.zero_mem w⟩,Prod.ext dg
    (Prod.ext ((ld_zero A L).trans hz.symm) ?_)⟩
  change res A g - 0 - bd A L w = _
  rw [sub_zero,hw]

include cont kill sim shape tateDual lag pt in
/-- Injectivity of the degree-two pairing on the residual Selmer fibre.
The trace and all products are on the actual submodules of bar cochains. -/
theorem radical (z : Y) (dz : upper A L z.val = 0)
    (test : ∀ x : X, restrict A L X Y stable x = 0 → tr (left A f L z.val x.val) = 0) :
    ∃ x : X, restrict A L X Y stable x = z := by
  let D := restrict A L X Y stable
  -- Remove the positive component, using H²(U)=0.
  obtain ⟨b,hb,db⟩ := shape.erase z
    (fun v => congrArg (fun t : Three A V => t.2.1 v) dz)
  let r : X := ⟨(0,b,0),shape.lift 0 (lc_zero N) b hb 0⟩
  let q := z - D r
  have hq : q.val.2.1 = 0 := sub_eq_zero.mpr db.symm
  have dq : upper A L q.val = 0 := by
    change linear₂ A L (z.val - diff A L r.val) = 0
    rw [map_sub,show linear₂ A L z.val = 0 from dz,
      show linear₂ A L (diff A L r.val) = 0 from upper_diff A L _,sub_zero]
  have tq : ∀ x : X, D x = 0 → tr (left A f L q.val x.val) = 0 := by
    intro x hx
    let C := (cont.evaluated kill sim stable).cups
    change C.P (z - restrict A L X Y stable r) x = 0
    change restrict A L X Y stable x = 0 at hx
    rw [map_sub, AddMonoidHom.sub_apply, C.chain, hx, map_zero, sub_zero]
    exact test x hx
  -- Correct the restriction functional by a positive cycle.
  obtain ⟨e,he⟩ := extend_test cont kill sim stable q tq
  obtain ⟨a,⟨y,hy⟩,ht⟩ := local_correction cont shape tateDual lag q hq e he
  let t := q + D y
  have et : t.val = q.val + put (k:=k) A (-a) := congrArg (q.val + ·) hy
  have dt : upper A L t.val = 0 := by
    change linear₂ A L (q.val + diff A L y.val) = 0
    rw [map_add,show linear₂ A L q.val = 0 from dq,
      show linear₂ A L (diff A L y.val) = 0 from upper_diff A L _,add_zero]
  have ht0 : t.val.2.1 = 0 := by rw [et]; change q.val.2.1 + 0 = 0; rw [add_zero,hq]
  -- The corrected cycle now pairs trivially with every global cycle.
  obtain ⟨x,hx⟩ := compact_boundary cont shape pt t ht0 dt (fun u hu du => by
    have et₁ : t.val.1 = q.val.1 := by rw [et]; exact add_zero _
    have et₂ : t.val.2.2 = q.val.2.2 - a := by rw [et]; exact (sub_eq_add_neg _ _).symm
    rw [et₁,et₂,compact_test A L f tr q.val a u, ht u hu du, sub_self])
  have eq : D x = t := Subtype.ext hx
  refine ⟨x - y + r, ?_⟩
  change D (x - y + r) = z
  rw [map_add, map_sub, eq]
  unfold t q
  abel

end Selmer.ResidualRows

#print axioms Selmer.ResidualRows.radical
