import MRField.Release.QACornerSheet

/-! Assembly for the probe session. The data required on inertia are
individual integral readings and the scalar switch characters. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace QACorner
open Finset MRChecks MRChecks.Cochains MRChecks.Power MRChecks.Expansion
open MRChecks.Inertia MRChecks.Directions MRChecks.Fresh
variable {ι R G U U' V W T T' : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J G U} {F' : Facets π z J G U'} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] (X : Levels F s V T)
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    [AddCommGroup T'] [DistribMulAction G T'] (Y : Levels F' s W T')
    (B : V →+ W →+ ZMod p)

def Facets.Starting (F : Facets π z J G U) (τ : ι → G) (l : List ι) :=
  ∀ i, l.getLast? = some i → ∀ I ⊆ J, F.raw (τ i) I ∈ multiples π 1 U

theorem Levels.starting (τ : ι → G) (l : List ι) (a : F.Starting τ l) :
    start τ X.oldVector l := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [start]
    constructor
    · intro hl
      subst l
      apply Poly.ext
      intro I hi
      obtain ⟨u,hu⟩ := a i rfl I hi
      rw [X.old_coeff _ hi,hu,pow_one,X.red_pi,map_zero]
    · apply ih
      intro j e
      cases l with
      | nil => cases e
      | cons k t => exact a j e

variable {Label : Type} [DecidableEq Label] (r : Split J)
    (τ : Cell r.pads Label → ι → G) (a : Cell r.pads Label) (c : Cell r.cells Label)

theorem mismatch (u : Cell r.pads Label) (i : ι) (hi : i ∉ J) :
    r.matchAt u a i = 0 := by
  have out : i ∉ r.pads := notMem_mono (Finset.union_subset r.il r.ir) hi
  rw [Split.matchAt,dite_eq_right out]

variable [Fact p.Prime] [DistribMulAction G (ZMod p)]

theorem Levels.old_sheet (b : G → ZMod p) (offset : ZMod p)
    (hb : ∀ g t, d1 b g t = X.product Y B J g t)
    (Z : G → Slot ι Label → V × W)
    (coeff : ∀ g I, I ⊆ r.cells →
      (X.red (F.raw g I),Y.red (F'.raw g I)) = Z g (cut c I))
    (trivX : ∀ u i, ∀ x : V, τ u i • x = x)
    (trivY : ∀ u i, ∀ y : W, τ u i • y = y)
    (trivA : ∀ u i, ∀ w : ZMod p, τ u i • w = w)
    (test : ∀ u i, ∀ j ∈ J, F.digit s (τ u i) j =
      if i = j then (r.matchAt u a i : ZMod p) else 0)
    (opp : ∀ g i, i ∈ J → F'.digit s g i = -F.digit s g i)
    (nx : ∀ u, F.Starting (τ u) r.l ∧ F.Starting (τ u) r.r)
    (ny : ∀ u, F'.Starting (τ u) r.l ∧ F'.Starting (τ u) r.r) :
    Old r Z τ a c (X.sheet Y B b offset hb) := by
  refine ⟨?_,?_,?_,fun u => fixes_of_trivial _ (trivA u),?_,?_⟩
  · intro g I hi
    have h : I ⊆ J := hi.trans sdiff_subset
    exact (Prod.ext (X.old_coeff g h) (Y.old_coeff g h)).trans (coeff g I hi)
  · intro u
    exact X.law (τ u) (r.matchAt u a) (trivX u) (mismatch r a u) (test u)
  · intro u
    apply Y.law (τ u) (-r.matchAt u a) (trivY u)
    · intro i hi
      rw [Pi.neg_apply,mismatch r a u i hi,neg_zero]
    intro i j hj
    rw [opp _ _ hj,test u i j hj,Pi.neg_apply,Int.cast_neg]
    split <;> simp
  · intro u
    exact ⟨X.starting _ _ (nx u).1,X.starting _ _ (nx u).2⟩
  · intro u
    exact ⟨Y.starting _ _ (ny u).1,Y.starting _ _ (ny u).2⟩

end QACorner
#print axioms QACorner.Levels.starting
#print axioms QACorner.Levels.old_sheet
