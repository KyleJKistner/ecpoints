import Bridge.LocalNormalPoints
import Selmer.FrameTuples
import Selmer.GeoControl

/-!
# Integral lattices in cyclic twist points

The regular lattice is pulled back to the invariants of a twisted
zero-sum tuple action. Evaluation at the identity of the finite quotient
recovers a tuple in the coefficient lattice. This works unchanged for a
trivial, unramified or wildly ramified character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

open Selmer Selmer.SwitchRing.Frame.Arithmetic Selmer.KummerPreimage
open scoped Fin.NatCast

namespace Twist

variable {p : ℕ} [NeZero p] {G A Z B : Type*} [Group G] [AddCommGroup A]
  [AddCommGroup Z] [AddCommGroup B]

def tailEquiv (p : ℕ) [NeZero p] (Z : Type*) [AddCommGroup Z] :
    Tuples p Z ≃+ (Fin (p-1) → Z) := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let t : Tuples (n+1) Z →+ (Fin n → Z) :=
      AddMonoidHom.mk' (fun x i => x.val i.succ) (fun _ _ => rfl)
    apply AddEquiv.ofBijective t
    constructor
    · intro x y h
      apply Subtype.ext
      funext i
      refine Fin.cases ?_ (congrFun h) i
      have hx : ∑ j, x.val j = 0 := x.property
      have hy : ∑ j, y.val j = 0 := y.property
      rw [Fin.sum_univ_succ, show (fun i : Fin n => x.val i.succ) = t y from h] at hx
      rw [Fin.sum_univ_succ] at hy
      exact add_right_cancel (hx.trans hy.symm)
    · intro v
      refine ⟨⟨Fin.cons (α := fun _ => Z) (-∑ i, v i) v, ?_⟩, funext fun i =>
          Fin.cons_succ (α := fun _ => Z) (-∑ j, v j) v i⟩
      change ∑ i, Fin.cons (α := fun _ => Z) (-∑ j, v j) v i = 0
      simp [Fin.sum_univ_succ]

section Pull
variable {N : Subgroup G} [N.Normal] {a : G → AddMonoid.End A}
  (D : NormalLattice N a Z) (χ : Additive (G ⧸ N) →+ Fin p)
  (U : G →* AddMonoid.End B) (e : B ≃+ Tuples p A)
  (law : ∀ g x i, (e (U g x)).val i = a g ((e x).val (i - χ (.ofMul (g : G ⧸ N)))))

def put (z : Tuples p Z) : Tuples p A := by
  refine ⟨fun i => D.j (fun t => z.val (i - χ (.ofMul t))), ?_⟩
  change ∑ i, D.j (fun t => z.val (i - χ (.ofMul t))) = 0
  rw [← map_sum]
  suffices h : (∑ i, fun t => z.val (i - χ (.ofMul t))) = 0 by rw [h,map_zero]
  funext t
  rw [Finset.sum_apply]
  exact (Equiv.sum_comp (Equiv.subRight (χ (.ofMul t))) z.val).trans z.property

lemma put_add (z w : Tuples p Z) : put D χ (z+w) = put D χ z + put D χ w := by
  apply Subtype.ext
  funext i
  exact map_add D.j (fun t => z.val (i - χ (.ofMul t))) (fun t => w.val (i - χ (.ofMul t)))

include law in
lemma put_fixed (z : Tuples p Z) : e.symm (put D χ z) ∈ rational U := by
  intro g
  apply e.injective
  apply Subtype.ext
  funext i
  rw [law,e.apply_symm_apply]
  change a g (D.j _) = D.j _
  rw [D.act]
  apply congrArg D.j
  funext t
  change z.val (_ - χ (-Additive.ofMul (g : G ⧸ N) + .ofMul t)) = _
  rw [map_add,map_neg]
  apply congrArg z.val
  abel

def embed : Tuples p Z →+ rational U where
  toFun z := ⟨e.symm (put D χ z), put_fixed D χ U e law z⟩
  map_add' x y := Subtype.ext (by change e.symm _ = e.symm _ + e.symm _; rw [put_add,map_add])
  map_zero' := by
    apply Subtype.ext
    change e.symm (put D χ 0) = 0
    rw [show put D χ 0 = 0 from by
      apply Subtype.ext
      exact funext fun i => map_zero D.j, map_zero]

lemma coord_embed (z : Tuples p Z) (i : Fin p) :
    (e (embed D χ U e law z).val).val i = D.j (fun t => z.val (i - χ (.ofMul t))) := by
  change (e (e.symm (put D χ z))).val i = _
  rw [e.apply_symm_apply]
  rfl

lemma embed_injective : Function.Injective (embed D χ U e law) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hc := congrArg (fun z : rational U => (e z.val).val i) h
  change (e (embed D χ U e law x).val).val i = (e (embed D χ U e law y).val).val i at hc
  rw [coord_embed,coord_embed] at hc
  have hd := congrFun (D.inj hc) 1
  change x.val (i - χ 0) = y.val (i - χ 0) at hd
  rwa [map_zero,sub_zero] at hd

lemma in_range (x : rational U) (hx : ∀ i, (e x.val).val i ∈ D.j.range) :
    x ∈ (embed D χ U e law).range := by
  choose v hv using hx
  have sum : ∑ i, v i = 0 := by
    apply D.inj
    rw [map_sum,map_zero]
    simp only [hv]
    exact (e x.val).property
  let z : Tuples p Z := ⟨fun i => v i 1, by
    change ∑ i, v i 1 = 0
    rw [← Finset.sum_apply,sum]
    rfl⟩
  refine ⟨z,Subtype.ext (e.injective (Subtype.ext (funext fun i => ?_)))⟩
  rw [coord_embed,← hv]
  apply congrArg D.j
  funext t
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective t
  have he := law g x.val i
  rw [x.property g,← hv,← hv,D.act] at he
  have ht := congrFun (D.inj he) (g : G ⧸ N)
  rw [inv_mul_cancel] at ht
  exact ht.symm

def quotient : rational U →+ (Fin p → (A ⧸ D.j.range)) :=
  AddMonoidHom.mk' (fun x i => QuotientAddGroup.mk' D.j.range ((e x.val).val i)) (by
    intro x y
    funext i
    change QuotientAddGroup.mk' D.j.range ((e (x.val+y.val)).val i) = _
    rw [map_add]
    exact map_add (QuotientAddGroup.mk' D.j.range) ((e x.val).val i) ((e y.val).val i))

include law in
lemma quotient_finite : Finite (quotient D U e).range := by
  have hs := Set.Finite.pi' (fun _ : Fin p => D.finite)
  apply Set.Finite.to_subtype
  apply hs.subset
  rintro _ ⟨x,rfl⟩ i
  refine ⟨⟨(e x.val).val i,?_⟩,rfl⟩
  intro g hg
  have eq := law g x.val i
  rw [x.property g,(QuotientGroup.eq_one_iff g).mpr hg] at eq
  change (e x.val).val i = a g ((e x.val).val (i - χ 0)) at eq
  rw [map_zero,sub_zero] at eq
  exact eq.symm

lemma embed_finite : (embed D χ U e law).range.FiniteIndex := by
  have : Finite (quotient D U e).range := quotient_finite D χ U e law
  have := AddSubgroup.finiteIndex_ker (quotient D U e)
  apply AddSubgroup.finiteIndex_of_le (H := (quotient D U e).ker)
  intro x hx
  apply in_range
  intro i
  exact (QuotientAddGroup.eq_zero_iff _).mp (congrFun (show quotient D U e x = 0 from hx) i)

lemma embed_shift (z : Tuples p Z) :
    e (embed D χ U e law (rotate p Z z)).val = rotate p A (e (embed D χ U e law z).val) := by
  apply Subtype.ext
  funext i
  rw [coord_embed,rotate_apply,coord_embed]
  apply congrArg D.j
  funext t
  rw [rotate_apply]
  apply congrArg z.val
  abel

include D χ law in
theorem lattice_embedding :
    ∃ j : Tuples p Z →+ rational U, Function.Injective j ∧ j.range.FiniteIndex ∧
      ∀ z, e (j (rotate p Z z)).val = rotate p A (e (j z).val) :=
  ⟨embed D χ U e law,embed_injective D χ U e law,embed_finite D χ U e law,
    embed_shift D χ U e law⟩
end Pull

section Action
variable (a : G →* AddMonoid.End A) (χ : Additive G →+ Fin p)

def step (g : G) : AddMonoid.End (Tuples p A) where
  toFun z := ⟨fun i => a g (z.val (i - χ (.ofMul g))),by
    change ∑ i, a g (z.val (i - χ (.ofMul g))) = 0
    rw [← map_sum]
    have h : ∑ i, z.val (i - χ (.ofMul g)) = 0 :=
      (Equiv.sum_comp (Equiv.subRight (χ (.ofMul g))) z.val).trans z.property
    rw [h,map_zero]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (a g))
  map_add' x y := Subtype.ext (funext fun i => map_add (a g)
    (x.val (i - χ (.ofMul g))) (y.val (i - χ (.ofMul g))))

def action : G →* AddMonoid.End (Tuples p A) where
  toFun := step a χ
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext i
    change a 1 (x.val (i - χ 0)) = x.val i
    rw [map_one,map_zero,sub_zero]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext i
    change a (g*h) (x.val (i - χ (.ofMul g + .ofMul h))) =
      a g (a h (x.val (i - χ (.ofMul g) - χ (.ofMul h))))
    rw [map_mul,map_add,sub_add_eq_sub_sub]
    rfl

lemma action_apply (g : G) (z : Tuples p A) (i : Fin p) :
    (action a χ g z).val i = a g (z.val (i - χ (.ofMul g))) := rfl

lemma commute (g : G) (z : Tuples p A) :
    action a χ g (rotate p A z) = rotate p A (action a χ g z) := by
  apply Subtype.ext
  funext i
  rw [action_apply,rotate_apply,rotate_apply,action_apply]
  rw [sub_add_eq_add_sub]

lemma kernel_open [TopologicalSpace G] (lc : Primitive.LC₁ (𝓝) (fun g => χ (.ofMul g))) :
    IsOpen ((AddMonoidHom.toMultiplicativeRight χ).ker : Set G) := by
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  change χ (.ofMul g) = 0 at hg
  exact (lc g).mono fun _ h => h.trans hg

end Action

section Geometric
open OAI.NumberTheory.RankCircuits.XL.Reef
variable {q : ℕ} [Fact q.Prime] {K : Type} [NormedField K] [CharZero K]
  [NormedAlgebra ℚ_[q] K] [IsAlgClosure ℚ_[q] K]
  (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (χ : Additive Gal(K/ℚ_[q]) →+ Fin p) (lc : Primitive.LC₁ (𝓝) (fun g => χ (.ofMul g)))
  (U : Gal(K/ℚ_[q]) →* AddMonoid.End B) (e : B ≃+ Tuples p (Pt (spread E K)))
  (law : ∀ g x i, (e (U g x)).val i =
    Pt.act (g : K →+* K) ((e x).val (i - χ (.ofMul g))))

include χ lc law in
theorem geometric :
    ∃ j : Tuples p ℤ_[q] →+ rational U, Function.Injective j ∧ j.range.FiniteIndex ∧
      ∀ z, e (j (rotate p ℤ_[q] z)).val = rotate p _ (e (j z).val) := by
  let d := AddMonoidHom.toMultiplicativeRight χ
  let N := d.ker
  obtain ⟨D⟩ := absolute_normal E N (kernel_open χ lc)
  let ψ := AddMonoidHom.toMultiplicativeRight.symm (QuotientGroup.lift N d le_rfl)
  exact lattice_embedding D ψ U e law

include E χ lc e law in
theorem local_chart :
    ∃ L : AddSubgroup (rational U), L.FiniteIndex ∧ Nonempty (L ≃+ (Fin (p-1) → ℤ_[q])) := by
  obtain ⟨i,hi,hf,_⟩ := geometric E χ lc U e law
  exact ⟨i.range,hf,⟨(AddMonoidHom.ofInjective hi).symm.trans (tailEquiv p _)⟩⟩

include E χ lc e law in
theorem index_of_norm {n k : ℕ} (hn : n ≠ 0)
    (hk : ‖(n : ℚ_[q])‖ = ‖(q : ℚ_[q]) ^ k‖) :
    Finite (AddSubgroup.torsionBy (rational U) (n : ℤ)) ∧
    Finite (rational U ⧸ (nsmulAddMonoidHom (α := rational U) n).range) ∧
    Nat.card (rational U ⧸ (nsmulAddMonoidHom (α := rational U) n).range) =
      q^(k*(p-1)) * Nat.card (AddSubgroup.torsionBy (rational U) (n : ℤ)) := by
  obtain ⟨i,hi,hf,_⟩ := geometric E χ lc U e law
  let f := (tailEquiv p ℤ_[q]).symm
  let j := i.comp f.toAddMonoidHom
  have hj : j.range.FiniteIndex := by
    have h : j.range = i.range := by
      rw [show j = i.comp _ from rfl,AddMonoidHom.range_comp,
        AddMonoidHom.range_eq_top.mpr f.surjective, AddSubgroup.map_top]
    exact h.symm ▸ hf
  exact Extension.via_lattice j (hi.comp f.injective) hn hk

include E χ lc e law in
theorem prime_power_index (r m : ℕ) (hr : r.Prime) :
    Nat.card (rational U ⧸ (nsmulAddMonoidHom (α := rational U) (r^m)).range) =
      r^((if r = q then m else 0)*(p-1)) *
        Nat.card (AddSubgroup.torsionBy (rational U) ((r^m : ℕ) : ℤ)) := by
  have h := (index_of_norm E χ lc U e law (pow_ne_zero _ hr.ne_zero)
    (Extension.norm_prime_power q r m hr)).2.2
  by_cases he : r = q <;> simpa [he] using h

end Geometric
end Twist
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.geometric
#print axioms ECPoints.PadicChart.Twist.local_chart
#print axioms ECPoints.PadicChart.Twist.index_of_norm
#print axioms ECPoints.PadicChart.Twist.prime_power_index
