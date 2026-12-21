import Selmer.LineCohomology
import Selmer.ResidualRows

/-!
# Lifting the surviving quotient class

Use a numerical ordinary Poitou–Tate input for the relaxed quotient
space, before imposing any of the Selmer conditions. At width-one test
places the relaxed space is already unramified, so its preliminary
annihilator F must be included in the dimension calculation. We only
need F contained in the final submodule-line condition.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Module Filter Primitive
open scoped Classical

variable {k L V R U B T Γ S : Type*} [Field k]
  [AddCommGroup L] [Module k L] [AddCommGroup V] [Module k V]
  [AddCommGroup R] [Module k R] [AddCommGroup U] [Module k U]
  [AddCommGroup B] [Module k B] [AddCommGroup T] [Module k T]

/-- The global and local arrows are i,j and a,b respectively.
U,B,T are sums of ordinary local H¹ for L,V,M. -/
structure Diagram (i : L →ₗ[k] V) (j : V →ₗ[k] R)
    (U B T : Type*) [AddCommGroup U] [Module k U]
    [AddCommGroup B] [Module k B] [AddCommGroup T] [Module k T] where
  l : L →ₗ[k] U
  v : V →ₗ[k] B
  m : R →ₗ[k] T
  a : U →ₗ[k] B
  b : B →ₗ[k] T
  left : ∀ t, v (i t) = a (l t)
  right : ∀ y, m (j y) = b (v y)
  middle : ∀ w, b w = 0 ↔ ∃ c, a c = w
  W : Submodule k B
  F : Submodule k U
  allow : F ≤ W.comap a
  pair : U →ₗ[k] (T →ₗ[k] k)
  perfect : Function.Surjective pair
  sym : B →ₗ[k] (B →ₗ[k] k)
  symmetric : ∀ x y, sym x y = sym y x
  adjoint : ∀ c y, sym (a c) y = pair c (b y)
  maximal : ∀ y, y ∈ W ↔ ∀ w ∈ W, sym y w = 0
  reciprocity : ∀ y, sym (v y) (v y) = 0
  orthogonal : ∀ c ∈ LinearMap.range l ⊔ F, ∀ x, pair c (m x) = 0

variable {i : L →ₗ[k] V} {j : V →ₗ[k] R} (D : Diagram i j U B T)

namespace Diagram

def IL := D.W.comap D.a
def IM := D.W.map D.b
def SL := D.IL.comap D.l
def SV := D.W.comap D.v
def SM := D.IM.comap D.m

def PT : Prop := finrank k (LinearMap.range D.l ⊔ D.F : Submodule k U) +
  finrank k (LinearMap.range D.m) = finrank k U

theorem dual (c : U) : c ∈ D.IL ↔ ∀ z ∈ D.IM, D.pair c z = 0 := by
  change D.a c ∈ D.W ↔ _
  rw [D.maximal]
  constructor
  · rintro h _ ⟨w,hw,rfl⟩
    rw [← D.adjoint,h w hw]
  · intro h w hw
    rw [D.adjoint]
    exact h _ ⟨w,hw,rfl⟩

theorem project : D.SV.map j ≤ D.SM := by
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨D.v y,hy,(D.right y).symm⟩

def ann (J : Submodule k T) : Submodule k U where
  carrier := {c | ∀ t ∈ J, D.pair c t = 0}
  zero_mem' := fun _ _ => by simp
  add_mem' := by intro c d hc hd t ht; simp [hc t ht,hd t ht]
  smul_mem' := by intro s c hc t ht; simp [hc t ht]

variable [FiniteDimensional k U] [FiniteDimensional k T]

theorem ann_rank (J : Submodule k T) : finrank k (D.ann J) + finrank k J = finrank k U := by
  let f : U →ₗ[k] (J →ₗ[k] k) := {
    toFun := fun c => (D.pair c).comp J.subtype
    map_add' := fun c d => LinearMap.ext (fun x => by simp)
    map_smul' := fun t c => LinearMap.ext (fun x => by simp) }
  have sur : Function.Surjective f := by
    intro q
    obtain ⟨e,he⟩ := q.exists_extend
    obtain ⟨c,hc⟩ := D.perfect e
    refine ⟨c,?_⟩
    change (D.pair c).comp J.subtype = q
    rw [hc,he]
  have ker : LinearMap.ker f = D.ann J := by
    ext c
    rw [LinearMap.mem_ker]
    exact ⟨fun h t ht => LinearMap.congr_fun h ⟨t,ht⟩,fun h => LinearMap.ext
      (fun t => h t.val t.property)⟩
  let basis := Module.finBasis k J
  let e : J ≃ₗ[k] (J →ₗ[k] k) := basis.equivFun.trans (basis.constr k)
  letI : Module.Finite k (J →ₗ[k] k) := Module.Finite.equiv e
  have h := f.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr sur,finrank_top,ker,← e.finrank_eq,add_comm] at h

theorem relaxed (pt : D.PT) : D.ann (LinearMap.range D.m) = LinearMap.range D.l ⊔ D.F := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro c hc _ ⟨x,rfl⟩
    exact D.orthogonal c hc x
  · exact Nat.add_right_cancel (pt.trans (D.ann_rank _).symm)

/-- Duality for the two Selmer structures follows from the relaxed
dimension, reciprocity and linear extension on a range. -/
theorem annihilator (pt : D.PT) :
    D.ann (D.SM.map D.m) = LinearMap.range D.l ⊔ D.IL := by
  apply le_antisymm
  · intro c hc
    let f : R × D.IM →ₗ[k] T := D.m.coprod (-D.IM.subtype)
    let p : R × D.IM →ₗ[k] k := ((D.pair c).comp D.m).coprod 0
    obtain ⟨e,he⟩ := ResidualRows.factor f p (by
      rintro ⟨x,w⟩ h
      change D.m x + -w.val = 0 at h
      have hw := sub_eq_zero.mp (show D.m x - w.val = 0 by rwa [sub_eq_add_neg])
      have hs : x ∈ D.SM := Submodule.mem_comap.mpr (hw.symm ▸ w.property)
      change D.pair c (D.m x) + 0 = 0
      rw [add_zero]
      exact hc _ ⟨x,hs,rfl⟩)
    obtain ⟨u,rfl⟩ := D.perfect e
    have hu : u ∈ D.IL := by
      rw [D.dual]
      intro z hz
      have t := he (0,⟨z,hz⟩)
      change D.pair u (D.m 0 + -z) = D.pair c (D.m 0) + 0 at t
      simpa only [map_zero,zero_add,map_neg,neg_eq_zero] using t
    have h : c-u ∈ D.ann (LinearMap.range D.m) := by
      rintro _ ⟨x,rfl⟩
      have t := he (x,0)
      change D.pair u (D.m x + -(0 : D.IM).val) = D.pair c (D.m x) + 0 at t
      simp only [Submodule.coe_zero,neg_zero,add_zero] at t
      rw [map_sub,LinearMap.sub_apply,t,sub_self]
    rw [D.relaxed pt] at h
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
    exact Submodule.mem_sup.mpr ⟨a,ha,b+u,D.IL.add_mem (D.allow hb) hu,
      by rw [← add_assoc,e,sub_add_cancel]⟩
  · refine sup_le ?_ ?_
    · rintro u hu _ ⟨x,_,rfl⟩
      exact D.orthogonal u (Submodule.mem_sup.mpr ⟨u,hu,0,D.F.zero_mem,add_zero _⟩) x
    · rintro u hu _ ⟨x,hx,rfl⟩
      exact (D.dual _).mp hu _ hx

/-- Self-pairing cancellation supplies the remaining orthogonality
constraint when the dual Selmer group is spanned by the class itself. -/
theorem correct (pt : D.PT) (odd : (2 : k) ≠ 0) (y : V)
    (spans : ∀ r ∈ D.SM, ∃ t : k, r = t • j y) (hy : j y ∈ D.SM)
    (zero : ∀ t, j (i t) = 0) : j y ∈ D.SV.map j := by
  obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hy)
  have eq : D.b (w - D.v y) = 0 := by rw [map_sub,he,D.right,sub_self]
  obtain ⟨c,hc⟩ := (D.middle _).mp eq
  have sum : D.v y + D.a c = w := by rw [hc,add_sub_cancel]
  have e := (D.maximal w).mp hw w hw
  have ax : D.b (D.a c) = 0 := (D.middle _).mpr ⟨c,rfl⟩
  rw [← sum] at e
  simp only [map_add,LinearMap.add_apply] at e
  rw [D.reciprocity,
    D.symmetric (D.v y) (D.a c),D.adjoint,D.adjoint,ax,map_zero,← D.right,
    zero_add,add_zero,← two_mul] at e
  have van := (mul_eq_zero.mp e).resolve_left odd
  have inAnn : c ∈ D.ann (D.SM.map D.m) := by
    rintro _ ⟨r,hr,rfl⟩
    obtain ⟨t,rfl⟩ := spans _ hr
    rw [map_smul,map_smul,van,smul_zero]
  rw [D.annihilator pt] at inAnn
  obtain ⟨_,⟨t,rfl⟩,u,hu,e⟩ := Submodule.mem_sup.mp inAnn
  refine ⟨y + i t,?_,by rw [map_add,zero,add_zero]⟩
  change D.v (y + i t) ∈ D.W
  rw [map_add,D.left]
  have h := D.W.sub_mem hw (show D.a u ∈ D.W from hu)
  rwa [← sum,← e,map_add,← add_assoc,add_sub_cancel_right] at h

end Diagram
end Selmer.Line

#print axioms Selmer.Line.Diagram.dual
#print axioms Selmer.Line.Diagram.relaxed
#print axioms Selmer.Line.Diagram.annihilator
#print axioms Selmer.Line.Diagram.correct
