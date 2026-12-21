import Bridge.SupportPolar

/-!
# The relaxed image at a single place

If the global image is its own orthogonal complement for the sum
pairing and the imposed conditions have this property place by place,
the projection of the relaxed space has it too. The correction from
the dual of the imposed quotient vanishes at the relaxed place.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ECPoints.PowerLocal
open Module Function
open scoped Classical

variable {k S X : Type} [Field k] [Fintype S] [AddCommGroup X] [Module k X]
  {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
  (B : ∀ v, V v →ₗ[k] V v →ₗ[k] k)
  (inj : ∀ v, Injective (B v))
  (W : ∀ v, Submodule k (V v))
  (self : ∀ v x, x ∈ W v ↔ ∀ y ∈ W v, B v x y = 0)
  (r : X →ₗ[k] (∀ v, V v))
  (pt : ∀ x, x ∈ LinearMap.range r ↔ ∀ y, ∑ v, B v (x v) (r y v) = 0)

def sumForm : (∀ v, V v) →ₗ[k] (∀ v, V v) →ₗ[k] k :=
  ∑ v, (B v).compl₁₂ (LinearMap.proj v) (LinearMap.proj v)

theorem sumForm_eval (x y : ∀ v, V v) :
    sumForm B x y = ∑ v, B v (x v) (y v) := by
  simp only [sumForm,LinearMap.sum_apply,LinearMap.compl₁₂_apply,LinearMap.proj_apply]

theorem sumForm_single (x : ∀ v, V v) (q : S) (y : V q) :
    sumForm B x (Pi.single q y) = B q (x q) y := by
  rw [sumForm_eval,Finset.sum_eq_single q,Pi.single_eq_same]
  · intro v _ h
    rw [Pi.single_eq_of_ne h,map_zero]
  · simp

include inj in
theorem sumForm_injective : Injective (sumForm B) := by
  intro x y h
  funext v
  apply inj v
  apply LinearMap.ext
  intro z
  rw [← sumForm_single,← sumForm_single,h]

omit [Fintype S] in
def away (q : S) : Submodule k (∀ v, V v) where
  carrier := {x | ∀ v, v ≠ q → x v ∈ W v}
  zero_mem' _ _ := Submodule.zero_mem _
  add_mem' hx hy v hv := (W v).add_mem (hx v hv) (hy v hv)
  smul_mem' a _ hx v hv := (W v).smul_mem a (hx v hv)

def relaxedImage (q : S) : Submodule k (V q) :=
  ((away W q).comap r).map ((LinearMap.proj q).comp r)

include inj self pt in
theorem relaxed_perp [FiniteDimensional k (∀ v, V v)] (q : S) (x : V q) :
    x ∈ relaxedImage W r q ↔ ∀ y ∈ relaxedImage W r q, B q x y = 0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have e := (pt _).mp ⟨a,rfl⟩ b
    change r a ∈ away W q at ha
    change r b ∈ away W q at hb
    rw [Finset.sum_eq_single q] at e
    · exact e
    · exact fun v _ h => (self v _).mp (ha v h) _ (hb v h)
    · simp
  intro h
  let a := (B q x).comp ((LinearMap.proj q).comp r)
  obtain ⟨w,hw,he⟩ := Global.Support.factor (away W q) r (sumForm B)
    (sumForm_injective B inj) a (fun y hy => h _ ⟨y,hy,rfl⟩)
  have ws (v : S) (y : V v) (hy : v ≠ q → y ∈ W v) : B v (w v) y = 0 := by
    rw [← sumForm_single]
    apply hw
    intro t ht
    by_cases htv : t = v
    · subst t
      rw [Pi.single_eq_same]
      exact hy ht
    · rw [Pi.single_eq_of_ne htv]
      exact Submodule.zero_mem _
  have wq : w q = 0 := by
    apply inj q
    rw [map_zero]
    exact LinearMap.ext (fun y => ws q y (fun hn => (hn rfl).elim))
  have hr : Pi.single q x - w ∈ LinearMap.range r := by
    apply (pt _).mpr
    intro y
    rw [← sumForm_eval,map_sub,LinearMap.sub_apply,he,sumForm_eval,Finset.sum_eq_single q,
      Pi.single_eq_same]
    · exact sub_self _
    · intro v _ hv
      rw [Pi.single_eq_of_ne hv,map_zero]
      rfl
    · simp
  obtain ⟨z,hz⟩ := hr
  refine ⟨z,?_,?_⟩
  · change r z ∈ away W q
    rw [hz]
    intro v hv
    rw [Pi.sub_apply,Pi.single_eq_of_ne hv,zero_sub]
    exact (W v).neg_mem ((self v _).mpr fun y hy => ws v y (fun _ => hy))
  · change r z q = x
    rw [hz,Pi.sub_apply,Pi.single_eq_same,wq,sub_zero]

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.relaxed_perp

namespace ECPoints.PowerLocal
open Module

section Plane
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem line_le (W Z : Submodule k V) (dim : finrank k W = 1)
    {x : V} (hx : x ∈ W) (hz : x ∈ Z) (hn : x ≠ 0) : W ≤ Z := by
  have h : 0 < finrank k (W ⊓ Z : Submodule k V) :=
    Module.finrank_pos_iff.mpr ⟨⟨⟨x,hx,hz⟩,0,fun he => hn (congrArg Subtype.val he)⟩⟩
  have he : W ⊓ Z = W := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact inf_eq_left.mp he

/-- In the split plane a self-annihilating line agrees with one of
the two complementary self-annihilating lines. -/
theorem split_axis (P : V →ₗ[k] V →ₗ[k] k) (symm : ∀ x y, P x y = P y x)
    (odd : (2 : k) ≠ 0) (U W Y : Submodule k V) (split : IsCompl W U)
    (dim : finrank k W = 1)
    (hu : ∀ x, x ∈ U ↔ ∀ y ∈ U, P x y = 0)
    (hw : ∀ x, x ∈ W ↔ ∀ y ∈ W, P x y = 0)
    (hy : ∀ x, x ∈ Y ↔ ∀ y ∈ Y, P x y = 0) :
    Y = U ∨ Y = W := by
  by_cases h : Y ≤ U
  · exact .inl (le_antisymm h fun x hx => (hy x).mpr fun y hy' =>
      (hu x).mp hx y (h hy'))
  right
  obtain ⟨x,hx,hnu⟩ := Set.not_subset.mp (show ¬ (Y : Set V) ⊆ (U : Set V) from h)
  obtain ⟨w,hww,u,huu,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ W ⊔ U by rw [split.sup_eq_top]; exact Submodule.mem_top)
  have hw0 : w ≠ 0 := fun e => hnu (by rw [e,zero_add]; exact huu)
  have hzero := (hy _).mp hx _ hx
  rw [map_add P,LinearMap.add_apply,map_add,map_add,(hw _).mp hww _ hww,
    (hu _).mp huu _ huu,zero_add,add_zero,symm w u,← two_mul] at hzero
  have hwu : W ≤ LinearMap.ker (P u) :=
    line_le _ _ dim hww ((mul_eq_zero.mp hzero).resolve_left odd) hw0
  have h₀ : u = 0 := (Submodule.eq_bot_iff _).mp split.inf_eq_bot u
    ⟨(hw u).mpr (fun _ hz => hwu hz),huu⟩
  rw [h₀,add_zero] at hx
  have hwY : W ≤ Y := line_le _ _ dim hww hx hw0
  exact le_antisymm (fun z hz => (hw z).mpr (fun y hy' => (hy z).mp hz y (hwY hy'))) hwY

end Plane
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.split_axis
