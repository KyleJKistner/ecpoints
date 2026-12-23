import MRChecks.Lifted
import MRChecks.Primitive
import Mathlib.Algebra.Module.ZMod

/-!
# The old scalar cochain and its variation

Take one squarefree coefficient before choosing a primitive. In particular
the top primitive only depends on the old cup and its allowed support.
The same integral defect gives the upper differential and the residual
three-cochain, with the latter computed on the constant dual coefficient.
-/
noncomputable section
set_option autoImplicit false
namespace QACorner
open Finset MRChecks MRChecks.Cochains MRChecks.Expansion MRChecks.Digits
variable {ι R G M N T W : Type} [DecidableEq ι] [CommRing R] [Group G]
    {p : ℕ} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
    [AddCommGroup N] [Module (ZMod p) N] [DistribMulAction G N]
    [AddCommGroup T] [DistribMulAction G T] [AddCommGroup W] [DistribMulAction G W]
    {π : R} {z : ι} {J : Finset ι}
    (X : Box π z J G (ZMod p) M T) (Y : Box π z J G (ZMod p) N W)
    (dot : X.V →+ Y.V →+ ZMod p)

/-- Coefficient I of the product in the square-zero algebra on J. -/
def entry (I : Finset ι) : M →+ N →+ ZMod p :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => ∑ H ∈ I.powerset, dot (X.read H x) (Y.read (I \ H) y))
    (by intro y w; simp only [map_add, sum_add_distrib]))
    (by
      intro x v
      apply AddMonoidHom.ext
      intro y
      simp only [AddMonoidHom.mk'_apply,map_add,AddMonoidHom.add_apply,sum_add_distrib])

theorem entry_apply (I : Finset ι) (x : M) (y : N) :
    entry X Y dot I x y =
      ∑ H ∈ I.powerset, dot (X.read H x) (Y.read (I \ H) y) := rfl

theorem insert_top (u : X.U) (y : N) :
    entry X Y dot J (insertTop X u) y = dot (X.red u) (Y.read ∅ y) := by
  rw [entry_apply, sum_eq_single_of_mem J (mem_powerset.mpr (Subset.refl J))]
  · rw [insertTop, X.coeff _ _ (Subset.refl J), ite_eq_left rfl, sdiff_self]
    rfl
  · intro H hH ne
    rw [insertTop, X.coeff _ _ (mem_powerset.mp hH), ite_eq_right ne, map_zero]
    rfl

def oldCup (I : Finset ι) := cup (entry X Y dot I) (old X) (old Y)
def mixed := cup (entry X Y dot J) (prime X) (old Y)

variable [DistribMulAction G (ZMod p)] [SMulCommClass G (ZMod p) (ZMod p)]

def correction (b : G → ZMod p) (g h : G) : ZMod p :=
  mixed X Y dot g h - psiCup (psi X) b g h

omit [SMulCommClass G (ZMod p) (ZMod p)] in
theorem old_closed (I : Finset ι) (he : Equivariant G (entry X Y dot I)) (g h k : G) :
    d2 (oldCup X Y dot I) g h k = 0 :=
  Primitive.closed _ he _ _ (crossed X) (crossed Y) g h k

/-- An upper lift of the left polynomial need only be crossed. No upper
value enters the primitive or the definition of the correction. -/
theorem variation (he : Equivariant G (entry X Y dot J)) (b : G → ZMod p)
    (hb : ∀ g h, d1 b g h = oldCup X Y dot J g h) (x : G → T) (hx : Crossed x) :
    ∃ a : G → G → X.U,
      (∀ g h, d1 (formal X - x) g h = finalDigit X (a g h)) ∧
      ∀ g h k, d2 (correction X Y dot b) g h k =
        dot (X.red (a g h)) (Y.read ∅ ((g*h) • old Y k)) := by
  obtain ⟨a,lo,hi⟩ := paired X x hx
  refine ⟨a,hi,?_⟩
  intro g h k
  have hs (d : ZMod p) (v : M) (w : N) :
      entry X Y dot J (d • v) w = d • entry X Y dot J v w := by
    exact ((entry X Y dot J).flip w).toZModLinearMap p |>.map_smul d v
  unfold correction mixed
  rw [Cochains.variation _ he hs (old X) (prime X) (old Y) (crossed Y)
        (psi X) (additive X) b hb,lo,insert_top]

def pullPair {A A' V V' : Type} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup V] [AddCommGroup V'] (left : A →+ V) (right : A' →+ V')
    (B : V →+ V' →+ ZMod p) : A →+ A' →+ ZMod p :=
  AddMonoidHom.mk' (fun a => (B (left a)).comp right) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.comp_apply,map_add,AddMonoidHom.add_apply])

/-- Change the residual coordinates before applying scalar reciprocity.
Only compatibility of the integral coefficient projections is needed. -/
theorem equations {V V' : Type} [AddCommGroup V] [AddCommGroup V']
    [DistribMulAction G V'] (left : X.V →+ V) (right : Y.V →+ V')
    (inj : V →+ T) (down : W →+ V') (B : V →+ V' →+ ZMod p)
    (hl : ∀ u, finalDigit X u = inj (left (X.red u)))
    (hr : ∀ v, down (Y.hi v) = right (Y.red v))
    (ha : ∀ (g : G) w, down (g • w) = g • down w)
    (he : Equivariant G (entry X Y (pullPair left right B) J))
    (b : G → ZMod p) (hb : ∀ g h, d1 b g h = oldCup X Y (pullPair left right B) J g h)
    (x : G → T) (hx : Crossed x) (y : G → Y.U) (hy : near Y y) :
    ∃ a : G → G → V,
      (∀ g h, d1 (formal X - x) g h = inj (a g h)) ∧
      ∀ g h k, d2 (correction X Y (pullPair left right B) b) g h k =
        B (a g h) ((g*h) • down (upper Y y k)) := by
  obtain ⟨a,hu,hd⟩ := variation X Y _ he b hb x hx
  refine ⟨fun g h => left (X.red (a g h)),fun g h => (hu g h).trans (hl _),?_⟩
  intro g h k
  obtain ⟨v,hv,eq⟩ := same Y hy (g*h) k
  rw [hd,← ha,hv,hr,eq]
  rfl

end QACorner
#print axioms QACorner.old_closed
#print axioms QACorner.variation
#print axioms QACorner.equations
