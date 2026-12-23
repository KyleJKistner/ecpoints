import MRChecks.Cochains
import Mathlib.Data.Finset.Basic

/-!
# A single secondary cochain from scalar local-global duality

The arithmetic inputs are continuous descent, a local-global principle
for a single scalar cocycle, and the coordinate description of a free
squarefree polynomial module. A choice of primitive can be fixed from
the allowed space of cochains and the old two-cochain alone.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Primitive
open Finset MRChecks.Cochains

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

def Solves (desc : (G → A) → Prop) (u : G → G → A) (b : G → A) :=
  desc b ∧ ∀ g h, d1 b g h = u g h

def pick (desc : (G → A) → Prop) (u : G → G → A) : G → A := by
  classical
  exact if ok : ∃ b, Solves desc u b then Classical.choose ok else 0

theorem solves {desc : (G → A) → Prop} {u : G → G → A}
    (h : ∃ b, Solves desc u b) : Solves desc u (pick desc u) := by
  unfold pick
  split
  · exact Classical.choose_spec h
  · contradiction

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [DistribMulAction G M] [DistribMulAction G N]

theorem closed (B : M →+ N →+ A) (he : Equivariant G B)
    (x : G → M) (y : G → N) (hx : Crossed x) (hy : Crossed y) (g h k : G) :
    d2 (cup B x y) g h k = 0 := by
  rw [d2_cup B he x y hy,d1,hx,add_comm (x g),← sub_sub,sub_self,zero_sub,neg_add_cancel,
    map_zero,AddMonoidHom.zero_apply]

variable {ι Place D : Type} [AddCommGroup D]
    {Z : Place → Type} [∀ i, AddCommGroup (Z i)]
    (J : Finset ι) (projH : Finset ι → A →+ D) (obs : ∀ i, (G → G → D) →+ Z i)
    (desc : (G → A) → Prop)

/-- Use the raw restriction at a test prime and restriction modulo
continuous boundaries at the other sites. The scalar map includes
the last digit. Local vanishing on the entire list suffices. -/
structure Data where
  F : Type
  [a : AddCommGroup F]
  [act : DistribMulAction G F]
  read : Finset ι → A →+ F
  pack : (Finset ι → F) → A
  unique : ∀ a b : A, (∀ H ⊆ J, read H a = read H b) → a = b
  coeff : ∀ v H, H ⊆ J → read H (pack v) = v H
  equiv : ∀ H ⊆ J, ∀ (g : G) b, read H (g • b) = g • read H b
  embed : F →+ D
  component : ∀ H ⊆ J, ∀ b, projH H b = embed (read H b)
  one : (G → F) → Prop
  two : (G → G → F) → Prop
  together : ∀ f : Finset ι → G → F, (∀ H ⊆ J, one (f H)) →
    desc (fun g => pack (fun H => f H g))
  localGlobal : ∀ u, two u → (∀ g h k, d2 u g h k = 0) →
    (∀ i, obs i (fun g h => embed (u g h)) = 0) → ∃ f, Solves one u f

attribute [instance] Data.a Data.act

variable (T : Data J projH obs desc)

def allowed (u : G → G → A) := ∀ H ⊆ J, T.two (fun g h => T.read H (u g h))

theorem scalar (u : G → G → A) (ok : allowed J projH obs desc T u)
    (cl : ∀ g h k, d2 u g h k = 0)
    (van : ∀ i, ∀ H ⊆ J, obs i (fun g h => projH H (u g h)) = 0)
    {H : Finset ι} (sub : H ⊆ J) :
    ∃ f, Solves T.one (fun g h => T.read H (u g h)) f := by
  apply T.localGlobal _ (ok H sub)
  · intro g h k
    have c := congrArg (T.read H) (cl g h k)
    simpa only [d2,map_sub,map_add,map_zero,T.equiv H sub] using c
  · intro i
    simpa only [T.component H sub] using van i H sub

theorem obtain_solution (u : G → G → A) (ok : allowed J projH obs desc T u)
    (cl : ∀ g h k, d2 u g h k = 0)
    (van : ∀ i, ∀ H ⊆ J, obs i (fun g h => projH H (u g h)) = 0) :
    Solves desc u (pick desc u) := by
  let f := fun H => pick T.one (fun g h => T.read H (u g h))
  have good (H) (sub : H ⊆ J) : Solves T.one (fun g h => T.read H (u g h)) (f H) :=
    solves (scalar J projH obs desc T u ok cl van sub)
  apply solves
  refine ⟨_,T.together f (fun H h => (good H h).1),?_⟩
  intro g h
  apply T.unique
  intro H sub
  simp only [d1,map_add,map_sub,T.equiv H sub,T.coeff _ H sub]
  exact (good H sub).2 g h

end MRChecks.Primitive
#print axioms MRChecks.Primitive.closed
#print axioms MRChecks.Primitive.obtain_solution
