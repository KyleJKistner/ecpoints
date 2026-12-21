import Bridge.TupleTransfer

/-!
# Tuples whose sum vanishes on each coset

For a finite abelian character with values in D, the relative augmentation
module consists of functions with zero sum on every coset of B ≤ D.
For D cyclic of order p^a and B of order p this is the lattice for the
primitive factor. The action uses translation by minus the character.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200

namespace ECPoints.RelativeTwist
open Function

variable {D : Type} [AddCommGroup D] (B : AddSubgroup D) [Fintype B]

def normZero (A : Type) [AddCommGroup A] : AddSubgroup (D → A) where
  carrier := {x | ∀ i : D, ∑ b : B, x (i + b.val) = 0}
  zero_mem' := by intro i; simp
  add_mem' {x y} hx hy i := by simp only [Pi.add_apply,Finset.sum_add_distrib,hx i,hy i,add_zero]
  neg_mem' {x} hx i := by simp only [Pi.neg_apply,Finset.sum_neg_distrib,hx i,neg_zero]

abbrev Tuples (A : Type) [AddCommGroup A] := ↥(normZero B A)

variable {A : Type} [AddCommGroup A]

def translate (d : D) : AddMonoid.End (Tuples B A) where
  toFun x := ⟨fun i => x.val (i+d),fun i => by
    change ∑ b : B, x.val (i + b.val + d) = 0
    simp only [add_right_comm i _ d]
    exact x.property (i+d)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem translate_apply (d : D) (x : Tuples B A) (i : D) :
    (translate B d x).val i = x.val (i+d) := rfl

theorem translate_sum (x : Tuples B A) :
    ∑ b : B, translate B b.val x = 0 := by
  apply Subtype.ext
  change (normZero B A).subtype (∑ b : B, translate B b.val x) = 0
  rw [map_sum]
  funext i
  rw [Finset.sum_apply]
  exact x.property i

def toTuple {V : Type} [AddCommGroup V] (f : A →+ V) :
    Tuples B A →+ Tuples B V where
  toFun x := ⟨fun i => f (x.val i),fun i => by
    change ∑ b : B, f (x.val (i+b.val)) = 0
    rw [← map_sum,x.property,map_zero]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' x y := Subtype.ext (funext fun i => map_add f (x.val i) (y.val i))

theorem toTuple_injective {V : Type} [AddCommGroup V] {f : A →+ V}
    (hf : Injective f) : Injective (toTuple B f) :=
  fun _ _ h => Subtype.ext (funext fun i => hf (congrFun (congrArg Subtype.val h) i))

def trace (x : D → A) (i : D) : A := ∑ b : B, x (i + b.val)

theorem trace_add (x : D → A) (i : D) (b : B) :
    trace B x (i + b.val) = trace B x i := by
  unfold trace
  simp only [add_assoc]
  exact Equiv.sum_comp (Equiv.addLeft b) (fun c : B => x (i+c.val))

def project : (D → A) →+ Tuples B A where
  toFun x := ⟨fun i => Fintype.card B • x i - trace B x i, fun i => by
    change ∑ b : B, (Fintype.card B • x (i+b.val) - trace B x (i+b.val)) = 0
    simp only [trace_add,Finset.sum_sub_distrib,← Finset.smul_sum,Finset.sum_const,
      Finset.card_univ]
    exact sub_self _⟩
  map_zero' := by apply Subtype.ext; funext; simp [trace]
  map_add' x y := by
    apply Subtype.ext
    funext i
    change Fintype.card B • (x i + y i) - trace B (x+y) i =
      (Fintype.card B • x i - trace B x i) + (Fintype.card B • y i - trace B y i)
    simp only [smul_add,trace,Pi.add_apply,Finset.sum_add_distrib]
    abel

theorem project_apply (x : D → A) (i : D) :
    (project B x).val i = Fintype.card B • x i - trace B x i := rfl


variable {G : Type} [Group G] (a : G →* AddMonoid.End A) (χ : Additive G →+ D)

def action : G →* AddMonoid.End (Tuples B A) where
  toFun g := (toTuple B (a g)).comp (translate B (-χ (.ofMul g)))
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext i
    change a 1 (x.val (i + -χ 0)) = x.val i
    rw [map_one,map_zero,neg_zero,add_zero]
    rfl
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    funext i
    change a (g*h) (x.val (i + -χ (.ofMul g + .ofMul h))) =
      a g (a h (x.val (i + -χ (.ofMul g) + -χ (.ofMul h))))
    rw [map_mul,map_add,neg_add,add_assoc]
    rfl

theorem action_apply (g : G) (x : Tuples B A) (i : D) :
    (action B a χ g x).val i = a g (x.val (i - χ (.ofMul g))) := by
  rw [sub_eq_add_neg]
  rfl

theorem commute (d : D) (g : G) (x : Tuples B A) :
    action B a χ g (translate B d x) = translate B d (action B a χ g x) := by
  apply Subtype.ext
  funext i
  rw [action_apply,translate_apply,translate_apply,action_apply,sub_add_eq_add_sub]

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.project
#print axioms ECPoints.RelativeTwist.translate_sum
#print axioms ECPoints.RelativeTwist.action
