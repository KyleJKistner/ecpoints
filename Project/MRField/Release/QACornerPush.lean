import MRField.Release.QACornerAllowed

/-!
# Projecting locally finite cochains

Take the union of the finite tests on the source before mapping to
a summand or quotient. Every representative has a uniform finite
bound, also when the map has a large kernel.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace QACorner.LocalRule
open MRField
variable {A M N V : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
    {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End V}
    (d : LocalRule D A) (f : M →+ N) (e : ∀ x, f (D x) = E (f x))

def image : AddSubgroup (A → N) where
  carrier := {x | ∃ u ∈ d.test, (∃ n : ℕ, (pointwise D ^ n) u = 0) ∧ ∀ g, f (u g) = x g}
  zero_mem' := ⟨0,d.test.zero_mem,⟨0,map_zero _⟩,fun _ => map_zero f⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,⟨n,hn⟩,eu⟩ ⟨v,hv,⟨m,hm⟩,ev⟩
    refine ⟨u+v,d.test.add_mem hu hv,⟨n+m,?_⟩,fun g => ?_⟩
    · exact (level (pointwise D) (n+m)).add_mem
        (level.mono _ (Nat.le_add_right n m) (show u ∈ level (pointwise D) n from hn))
        (level.mono _ (Nat.le_add_left m n) (show v ∈ level (pointwise D) m from hm))
    · rw [Pi.add_apply,Pi.add_apply,map_add,eu,ev]
  neg_mem' := by
    rintro _ ⟨u,hu,⟨n,hn⟩,eu⟩
    exact ⟨-u,d.test.neg_mem hu,⟨n,by rw [map_neg,hn,neg_zero]⟩,
      fun g => by rw [Pi.neg_apply,Pi.neg_apply,map_neg,eu]⟩

include e in
theorem image_closed {x} (h : x ∈ d.image f) : pointwise E x ∈ d.image f := by
  obtain ⟨u,hu,⟨n,hn⟩,eq⟩ := h
  refine ⟨pointwise D u,d.closed u hu,⟨n,?_⟩,fun g => ?_⟩
  · rw [← end_mul,← pow_succ,pow_succ',end_mul,hn,map_zero]
  change f (D (u g)) = E (x g)
  rw [e,eq]

include e in
theorem image_step {x} (h : x ∈ d.image f) : ∃ y ∈ d.image f, pointwise E y = x := by
  obtain ⟨u,hu,⟨n,hn⟩,eq⟩ := h
  obtain ⟨v,hv,ev⟩ := d.step n u hu hn
  refine ⟨f ∘ v,⟨v,hv,⟨n+1,by rw [pow_succ,end_mul,ev,hn]⟩,fun _ => rfl⟩,?_⟩
  funext g
  exact (e _).symm.trans ((congrArg f (congrFun ev g)).trans (eq g))

def push : LocalRule E A :=
  ⟨d.image f,fun _ => d.image_closed f e,fun _ _ h _ => d.image_step f e h⟩

theorem push_mem {x : A → N} : x ∈ (d.push f e).test ↔
    ∃ n : ℕ, ∃ u ∈ d.test, (∀ g, (D^n) (u g) = 0) ∧ ∀ g, f (u g) = x g := by
  constructor
  · rintro ⟨u,hu,⟨n,hn⟩,eq⟩
    exact ⟨n,u,hu,fun g => (pointwise_power D n u g).symm.trans (congrFun hn g),eq⟩
  rintro ⟨n,u,hu,hn,eq⟩
  exact ⟨u,hu,⟨n,funext fun g => (pointwise_power D n u g).trans (hn g)⟩,eq⟩

theorem push_comp (g : N →+ V) (hg : ∀ y, g (E y) = F (g y)) :
    ((d.push f e).push g hg).test =
      (d.push (g.comp f) (E := F) (fun x => by simp only [AddMonoidHom.comp_apply,e,hg])).test := by
  ext x
  constructor
  · rintro ⟨v,⟨u,hu,k,eu⟩,_,ev⟩
    exact ⟨u,hu,k,fun i => (congrArg g (eu i)).trans (ev i)⟩
  rintro ⟨u,hu,⟨n,k⟩,eu⟩
  refine ⟨f ∘ u,⟨u,hu,⟨n,k⟩,fun _ => rfl⟩,⟨n,?_⟩,eu⟩
  funext i
  rw [pointwise_power,Function.comp_apply,← LiftGap.powers e,← pointwise_power,k,
    Pi.zero_apply,map_zero]
  rfl

end QACorner.LocalRule
#print axioms QACorner.LocalRule.image_step
#print axioms QACorner.LocalRule.push
#print axioms QACorner.LocalRule.push_mem
#print axioms QACorner.LocalRule.push_comp
