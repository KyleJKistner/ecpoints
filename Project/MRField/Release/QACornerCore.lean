import MRField.Release.QACornerLifts

/-!
# Assemble the two crossed lifts and the old primitive

The corrected scalar cochain has no free error term. The cochain in the
two differential formulas is obtained from the same integral defect.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QACorner
open Finset MRChecks MRChecks.Expansion MRChecks.Cochains MRChecks.Interpolation
open MRChecks.Digits Filter Topology
open Function (uncurry)
variable {ι R G U U' V W T T' A : Type} [DecidableEq ι] [CommRing R] [Group G]
    [AddCommGroup U] [Module R U] [AddCommGroup U'] [Module R U']
    {π : R} {z : ι} {J : Finset ι} {p : ℕ}
    {F : Facets π z J G U} {F' : Facets π z J G U'} {s : R →+* ZMod p}
    [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [AddCommGroup T] [DistribMulAction G T] (X : Levels F s V T)
    [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    [AddCommGroup T'] [DistribMulAction G T'] (Y : Levels F' s W T')
    (B : V →+ W →+ ZMod p) (τ : A → G)

variable [TopologicalSpace G]

def Facets.continuous (F : Facets π z J G U) :=
  ∀ H ⊂ insert z J, (fun g => eval π (F.raw g) H) ∈ adic π G U

namespace Levels

abbrev oldVector :=
  letI := X.oldAction
  old X.box

abbrev derivativeVector :=
  letI := X.oldAction
  prime X.box

theorem old_continuous (h : F.continuous) : IsLocallyConstant X.oldVector := by
  let ax := X.oldAction
  exact old_lc X.box h

theorem derivative_continuous (h : F.continuous) :
    IsLocallyConstant X.derivativeVector := by
  let ax := X.oldAction
  exact prime_lc X.box h

theorem delta_continuous (h : F.continuous) (x : X.Solution) :
    IsLocallyConstant (X.delta x.val) := by
  let ax := X.oldAction
  exact (formal_lc X.box h).sub x.lc

variable [DistribMulAction G (ZMod p)]

def secondary (b : G → ZMod p) (g t : G) :=
  X.derivative Y B g t - F.digit s g z * (g • b t)

def Primitive (b : G → ZMod p) :=
  IsLocallyConstant b ∧ ∀ g t, d1 b g t = X.product Y B J g t

variable [ContinuousMul G]

omit [DistribMulAction G (ZMod p)] in
theorem product_lc (hx : F.continuous) (hy : F'.continuous) (I : Finset ι) :
    IsLocallyConstant (uncurry (X.product Y B I)) := by
  let ax := X.oldAction
  let ay := Y.oldAction
  exact cup_lc (entry X.box Y.box B I) (crossed Y.box) (X.old_continuous hx)
    (Y.old_continuous hy)

theorem secondary_lc (hx : F.continuous) (hy : F'.continuous)
    (lp : IsLocallyConstant (fun g => F.digit s g z))
    (la : ∀ c : ZMod p, IsLocallyConstant (fun g : G => g • c))
    {b : G → ZMod p} (lb : IsLocallyConstant b) :
    IsLocallyConstant (uncurry (X.secondary Y B b)) := by
  let ax := X.oldAction
  let ay := Y.oldAction
  have lm := cup_lc (entry X.box Y.box B J) (crossed Y.box)
    (X.derivative_continuous hx) (Y.old_continuous hy)
  have ls : IsLocallyConstant (fun v : G × G => v.1 • b v.2) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    rintro ⟨g,t⟩
    filter_upwards [(continuous_snd.tendsto (g,t)).eventually (lb.eventually_eq t),
      (continuous_fst.tendsto (g,t)).eventually ((la (b t)).eventually_eq g)] with w e f
    change b w.2 = b t at e
    rw [e]
    exact f
  exact lm.sub ((lp.comp_continuous continuous_fst).mul ls)

variable [SMulCommClass G (ZMod p) (ZMod p)]

theorem corrected (hx : F.continuous) (hy : F'.continuous)
    (lp : IsLocallyConstant (fun g => F.digit s g z))
    (la : ∀ c : ZMod p, IsLocallyConstant (fun g : G => g • c))
    (eq : Equivariant G B) (opp : ∀ g i, i ∈ J → F'.digit s g i = -F.digit s g i)
    (x : X.Solution) (y : Y.Solution) {b : G → ZMod p} (hb : X.Primitive Y B b)
    (inj : V →+ T) (down : T' →+ W)
    (hl : ∀ u, X.hi (π^(#J+1) • u) = inj (X.red u))
    (hr : ∀ v, down (Y.hi v) = Y.red v)
    (ha : ∀ (g : G) w, down (g • w) = g • down w) :
    IsLocallyConstant (X.delta x.val) ∧ IsLocallyConstant (Y.high y.val) ∧
    IsLocallyConstant (uncurry (X.secondary Y B b)) ∧ Crossed (Y.high y.val) ∧
    ∃ a : G → G → V,
      (∀ g t, d1 (X.delta x.val) g t = inj (a g t)) ∧
      ∀ g t u, d2 (X.secondary Y B b) g t u =
        B (a g t) ((g*t) • down (Y.high y.val u)) := by
  let ax := X.oldAction
  let ay := Y.oldAction
  refine ⟨X.delta_continuous hx x,y.lc,X.secondary_lc Y B hx hy lp la hb.1,y.cross,?_⟩
  exact QACorner.equations X.box Y.box (AddMonoidHom.id V) (AddMonoidHom.id W)
    inj down B hl hr ha (X.equivariant Y B eq opp J (Subset.refl J))
    b hb.2 (X.high x.val) x.cross y.val y.close

end Levels
end QACorner
#print axioms QACorner.Levels.product_lc
#print axioms QACorner.Levels.secondary_lc
#print axioms QACorner.Levels.corrected
